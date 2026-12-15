
import os
import io
import h5py
import requests
import numpy as np
import matplotlib.pyplot as plt
from gwosc.datasets import event_gps
from gwosc.locate import get_event_urls
from scipy.signal import welch
from scipy.interpolate import interp1d
from scipy.optimize import curve_fit

# ============================================================================
# 1. ТЕОРЕТИЧЕСКАЯ ФОРМУЛА ИЗ LEAN 4 (`GravitationalWaveEchoUnitarity.lean`)
# ============================================================================

def gw_echo_power_modulation(f, R_amp, dt_echo, phi0):
    delta_phi = 2.0 * np.pi * f * dt_echo + phi0
    return 1.0 + R_amp**2 + 2.0 * R_amp * np.cos(delta_phi)

def planck_echo_delay_estimate(M_solar):
    G = 6.67430e-11
    c = 2.99792458e8
    M_sun = 1.98847e30
    m_planck = 2.176434e-8
    M = M_solar * M_sun
    t_g = G * M / c**3
    return 4.0 * t_g * np.log(M / m_planck)

# ============================================================================
# 2. ЗАГРУЗКА И КЭШИРОВАНИЕ ДАННЫХ LIGO (H1 + L1)
# ============================================================================

def fetch_ligo_hdf5_cached(event, detector, cache_dir="simulations/cache"):
    os.makedirs(cache_dir, exist_ok=True)
    gps = event_gps(event)
    urls = get_event_urls(event, detector=detector, format="hdf5")
    url = next((u for u in urls if "32sec" in u or "R1" in u), urls[0])
    fname = os.path.join(cache_dir, url.split("/")[-1])

    if os.path.exists(fname):
        print(f"Loading from local cache ({detector}): {fname}")
        with open(fname, "rb") as fp:
            raw_bytes = fp.read()
    else:
        print(f"Downloading HDF5 from GWOSC ({detector}):\n   {url}")
        resp = requests.get(url, timeout=60)
        resp.raise_for_status()
        raw_bytes = resp.content
        with open(fname, "wb") as fp:
            fp.write(raw_bytes)

    with h5py.File(io.BytesIO(raw_bytes), "r") as f:
        strain = f["strain"]["Strain"][:]
        t0 = f["meta"]["GPSstart"][()]
        dt = f["strain"]["Strain"].attrs["Xspacing"]
    fs = 1.0 / dt
    return strain, t0, fs, gps

def whiten_strain_safe(strain, t0, fs, gps_event, fftlength=4.0):
    """Безопасное отбеливание (whitening) с защитой от технических разрывов NaN в 4096s файлах."""
    valid_mask = np.isfinite(strain)
    clean_strain = np.where(valid_mask, strain, 0.0)

    # Оцениваем PSD Уэлча по чистому 64-секундному участку вокруг слияния
    i_ref0 = max(0, int(round((gps_event - 60.0 - t0) * fs)))
    i_ref1 = min(len(clean_strain), int(round((gps_event + 6.0 - t0) * fs)))
    ref_seg = clean_strain[i_ref0:i_ref1]
    if not np.all(valid_mask[i_ref0:i_ref1]):
        ref_seg = clean_strain[valid_mask][:int(64 * fs)]

    nperseg = int(fftlength * fs)
    freqs_psd, psd = welch(ref_seg, fs=fs, nperseg=nperseg)
    psd_interp = interp1d(freqs_psd, psd, bounds_error=False, fill_value="extrapolate")

    n = len(clean_strain)
    freqs_fft = np.fft.rfftfreq(n, d=1.0 / fs)
    hf = np.fft.rfft(clean_strain)
    norm = np.sqrt(np.maximum(psd_interp(freqs_fft), 1e-50) * fs / 2.0)
    whitened = np.fft.irfft(hf / norm, n=n)
    return whitened, valid_mask

def crop_segment(data, valid_mask, t_start_file, fs, seg_start, duration):
    i0 = int(round((seg_start - t_start_file) * fs))
    i1 = i0 + int(round(duration * fs))
    if i0 < 0 or i1 > len(data):
        return None
    # Проверяем, что в окне нет пропусков данных (NaN) и нулевых вставок
    if not np.all(valid_mask[i0:i1]):
        return None
    seg = data[i0:i1]
    if np.std(seg) < 1e-12:
        return None
    return seg

EVENT = "GW150914"
M_FINAL_SOLAR = 62.0
DETECTOR_TIME_OFFSETS = {"H1": 0.0, "L1": -0.0069}

dt_theory = planck_echo_delay_estimate(M_FINAL_SOLAR)
t_duration = 1.2

def extract_normalized_spectrum(seg, fs, ref_psd_mean=None):
    window = np.hanning(len(seg))
    freqs = np.fft.rfftfreq(len(seg), d=1.0 / fs)
    psd = np.abs(np.fft.rfft(seg * window)) ** 2
    band = (freqs >= 40.0) & (freqs <= 300.0)
    f_b = freqs[band]
    norm = np.mean(psd[band]) if ref_psd_mean is None else ref_psd_mean
    return f_b, psd[band] / norm, np.mean(psd[band])

def fit_fabry_perot(f_b, M_spec):
    def model(f, R_amp, phi0):
        return gw_echo_power_modulation(f, R_amp, dt_theory, phi0)
    popt, pcov = curve_fit(
        model, f_b, M_spec,
        p0=[0.05, 0.0],
        bounds=([0.0, -np.pi], [1.0, np.pi]),
        maxfev=5000
    )
    return popt[0], popt[1], np.sqrt(np.diag(pcov))[0]

# ============================================================================
# 3. ОБРАБОТКА ОБОИХ ДЕТЕКТОРОВ (H1 И L1) И СОВМЕСТНЫЙ АНАЛИЗ
# ============================================================================

det_data = {}
for det in ["H1", "L1"]:
    strain, t0, fs, gps = fetch_ligo_hdf5_cached(EVENT, det)
    whitened, vmask = whiten_strain_safe(strain, t0, fs, gps, fftlength=4.0)
    det_data[det] = {"whitened": whitened, "valid": vmask, "t0": t0, "fs": fs, "gps": gps}

t0_common = max(det_data["H1"]["t0"], det_data["L1"]["t0"])
gps_event = det_data["H1"]["gps"]

available_pre_time = (gps_event - t0_common) - 3.5
max_windows = max(8, int(available_pre_time // 1.25))

noise_R = {"H1": [], "L1": [], "JOINT": []}
noise_psd_means = {"H1": [], "L1": []}

print(f"Running multi-detector analysis across up to {max_windows} synchronous windows...")
for idx in range(max_windows):
    win_base = gps_event - 3.0 - (idx + 1) * 1.25
    if win_base < t0_common + 1.0:
        break

    segs = {}
    for det in ["H1", "L1"]:
        d = det_data[det]
        segs[det] = crop_segment(d["whitened"], d["valid"], d["t0"], d["fs"],
                                 win_base + DETECTOR_TIME_OFFSETS[det], t_duration)
    if segs["H1"] is None or segs["L1"] is None:
        continue

    spec_pair = {}
    for det in ["H1", "L1"]:
        f_band, M_n, psd_m = extract_normalized_spectrum(segs[det], det_data[det]["fs"])
        R_n, _, _ = fit_fabry_perot(f_band, M_n)
        noise_R[det].append(R_n)
        noise_psd_means[det].append(psd_m)
        spec_pair[det] = M_n

    M_joint_bg = 0.5 * (spec_pair["H1"] + spec_pair["L1"])
    R_joint_n, _, _ = fit_fabry_perot(f_band, M_joint_bg)
    noise_R["JOINT"].append(R_joint_n)

for k in noise_R:
    noise_R[k] = np.array(noise_R[k])

results = {}
M_on_source = {}
for det in ["H1", "L1"]:
    d = det_data[det]
    ref_mean = np.mean(noise_psd_means[det])
    seg_on = crop_segment(d["whitened"], d["valid"], d["t0"], d["fs"],
                          gps_event + 0.05 + DETECTOR_TIME_OFFSETS[det], t_duration)
    f_band, M_obs, _ = extract_normalized_spectrum(seg_on, d["fs"], ref_psd_mean=ref_mean)
    R_fit, phi_fit, R_err = fit_fabry_perot(f_band, M_obs)
    p_val = np.mean(noise_R[det] >= R_fit)
    r_95 = np.percentile(noise_R[det], 95)
    r_up = max(R_fit, r_95)
    results[det] = (R_fit, phi_fit, R_err, p_val, r_95, r_up)
    M_on_source[det] = M_obs

M_joint_on = 0.5 * (M_on_source["H1"] + M_on_source["L1"])
R_j_fit, phi_j_fit, R_j_err = fit_fabry_perot(f_band, M_joint_on)
p_j_val = np.mean(noise_R["JOINT"] >= R_j_fit)
r_j_95 = np.percentile(noise_R["JOINT"], 95)
r_j_up = max(R_j_fit, r_j_95)
results["JOINT"] = (R_j_fit, phi_j_fit, R_j_err, p_j_val, r_j_95, r_j_up)

print("\n" + "=" * 78)
print(f"MULTI-DETECTOR REPORT FOR {EVENT} (H1, L1 AND H1+L1):")
print(f"   Theoretical Planck echo delay: dt_echo = {dt_theory:.4f} s | Clean windows: {len(noise_R['JOINT'])}")
print("-" * 78)
print(f"{'Detector':<14} | {'R_fit +/- err':<17} | {'<R_bg> +/- std':<17} | {'p-value':<8} | {'R_upper (95%)':<14} | {'Max M(f)':<10}")
print("-" * 78)
for label, key in [("Hanford H1", "H1"), ("Livingston L1", "L1"), ("Joint H1+L1", "JOINT")]:
    rf, _, rerr, pv, _, rup = results[key]
    bg_m, bg_s = np.mean(noise_R[key]), np.std(noise_R[key])
    print(f"{label:<14} | {rf:.4f} +/- {rerr:.4f} | {bg_m:.4f} +/- {bg_s:.4f} | {pv:<8.3f} | {rup:<14.4f} | {(1+rup)**2:<10.4f}")
print("=" * 78)

# ============================================================================
# 4. ПУБЛИКАЦИОННАЯ ВИЗУАЛИЗАЦИЯ (PNG 300 DPI + ВЕКТОРНЫЙ PDF ДЛЯ LATEX)
# ============================================================================

plt.rcParams.update({"font.size": 10, "axes.labelsize": 10, "axes.titlesize": 11})
fig, axes = plt.subplots(2, 2, figsize=(13, 8.5))

axes[0, 0].plot(f_band, M_on_source["H1"], color="steelblue", alpha=0.45, lw=0.9, label="Hanford (H1)")
axes[0, 0].plot(f_band, M_on_source["L1"], color="darkorange", alpha=0.45, lw=0.9, label="Livingston (L1)")
axes[0, 0].axhline(1.0, color="gray", ls=":", lw=1)
axes[0, 0].set_title(f"(a) Individual post-ringdown spectra ({EVENT})")
axes[0, 0].set_xlabel("Frequency f, Hz")
axes[0, 0].set_ylabel("Normalized power M(f)")
axes[0, 0].set_ylim(0, 5.5)
axes[0, 0].legend(loc="upper right", fontsize=9)
axes[0, 0].grid(True, alpha=0.25)

axes[0, 1].plot(f_band, M_joint_on, color="teal", alpha=0.65, lw=1.0, label="Joint spectrum (M_H1 + M_L1)/2")
axes[0, 1].plot(f_band, gw_echo_power_modulation(f_band, R_j_fit, dt_theory, phi_j_fit), color="crimson", lw=1.6,
                label=f"Fabry-Perot fit (R_fit={R_j_fit:.3f})")
axes[0, 1].axhline((1 + r_j_up)**2, color="darkred", ls="--", lw=1.3,
                   label=f"95% CL envelope (1+R_95)^2 = {(1+r_j_up)**2:.3f}")
axes[0, 1].set_title("(b) Joint H1+L1 spectrum & Fabry-Perot envelope")
axes[0, 1].set_xlabel("Frequency f, Hz")
axes[0, 1].set_ylabel("Normalized joint power M_joint(f)")
axes[0, 1].set_ylim(0, 4.0)
axes[0, 1].legend(loc="upper right", fontsize=9)
axes[0, 1].grid(True, alpha=0.25)

bins = np.linspace(0, 0.25, 31)
axes[1, 0].hist(noise_R["H1"], bins=bins, density=True, color="steelblue", alpha=0.5, edgecolor="black", lw=0.5, label="Background H1")
axes[1, 0].hist(noise_R["L1"], bins=bins, density=True, color="darkorange", alpha=0.45, edgecolor="black", lw=0.5, label="Background L1")
axes[1, 0].axvline(results["H1"][0], color="navy", lw=1.8, label=f"H1 R_fit={results['H1'][0]:.3f} (p={results['H1'][3]:.2f})")
axes[1, 0].axvline(results["L1"][0], color="saddlebrown", lw=1.8, ls="-.", label=f"L1 R_fit={results['L1'][0]:.3f} (p={results['L1'][3]:.2f})")
axes[1, 0].set_title(f"(c) Background distributions H1 & L1 ({len(noise_R['H1'])} windows)")
axes[1, 0].set_xlabel("Reflection coefficient R_amp")
axes[1, 0].set_ylabel("Probability density")
axes[1, 0].legend(loc="upper right", fontsize=8.5)
axes[1, 0].grid(True, alpha=0.25)

axes[1, 1].hist(noise_R["JOINT"], bins=bins, density=True, color="teal", alpha=0.65, edgecolor="black", lw=0.6,
                label=f"Joint background H1+L1 ({len(noise_R['JOINT'])} windows)")
axes[1, 1].axvline(R_j_fit, color="crimson", lw=2.0, label=f"Post-ringdown R_fit={R_j_fit:.3f} (p={p_j_val:.2f})")
axes[1, 1].axvline(r_j_95, color="darkorange", ls="--", lw=1.6, label=f"95% CL upper bound R_upper={r_j_95:.3f}")
axes[1, 1].set_title("(d) Joint H1+L1 background distribution")
axes[1, 1].set_xlabel("Reflection coefficient R_amp")
axes[1, 1].set_ylabel("Probability density")
axes[1, 1].legend(loc="upper right", fontsize=8.5)
axes[1, 1].grid(True, alpha=0.25)

plt.tight_layout()
plt.savefig("simulations/gw150914_multidetector_echo.png", dpi=300)
plt.savefig("simulations/gw150914_multidetector_echo.pdf")
print("Saved figures: simulations/gw150914_multidetector_echo.png and .pdf")
plt.show()
