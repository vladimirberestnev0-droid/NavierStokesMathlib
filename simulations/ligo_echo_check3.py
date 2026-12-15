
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
# 1. ТЕОРЕТИЧЕСКИЕ ФОРМУЛЫ ИЗ LEAN 4 (`GravitationalWaveEchoUnitarity.lean`)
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
# 2. КОНФИГУРАЦИЯ КАТАЛОГА СОБЫТИЙ LIGO/VIRGO
# ============================================================================

EVENTS_CATALOG = [
    {
        "name": "GW150914",
        "run": "O1",
        "M_final": 62.0,       # Конечная масса ЧД (M_sun)
        "l1_offset": -0.0069,  # Задержка L1 относительно H1 (с)
        "f_low": 40.0,
        "f_high": 300.0,
        "ringdown_pad": 0.05,  # Отступ после пика слияния (с)
    },
    {
        "name": "GW170814",
        "run": "O2",
        "M_final": 53.2,       # Первое тройное обнаружение (H1+L1+V1)
        "l1_offset": -0.0080,
        "f_low": 40.0,
        "f_high": 300.0,
        "ringdown_pad": 0.05,
    },
    {
        "name": "GW190521",
        "run": "O3a",
        "M_final": 142.0,      # Сверхмассивная ЧД промежуточной массы
        "l1_offset": -0.0050,
        "f_low": 30.0,         # Более низкочастотный диапазон для тяжёлой ЧД
        "f_high": 220.0,
        "ringdown_pad": 0.08,
    },
]

# ============================================================================
# 3. ФУНКЦИИ ЗАГРУЗКИ, ОТБЕЛИВАНИЯ И СТАТИСТИЧЕСКОГО АНАЛИЗА
# ============================================================================

def fetch_ligo_hdf5_cached(event, detector, cache_dir="simulations/cache"):
    os.makedirs(cache_dir, exist_ok=True)
    gps = event_gps(event)
    urls = get_event_urls(event, detector=detector, format="hdf5")
    # Предпочитаем полные 4096-секундные файлы для высокой статистики фоновых окон
    url = next((u for u in urls if "4096" in u), urls[0])
    fname = os.path.join(cache_dir, url.split("/")[-1])

    if os.path.exists(fname):
        print(f"   [Cache] {event} ({detector}): {os.path.basename(fname)}")
        with open(fname, "rb") as fp:
            raw_bytes = fp.read()
    else:
        print(f"   [Download] {event} ({detector}) from GWOSC...")
        resp = requests.get(url, timeout=90)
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
    valid_mask = np.isfinite(strain)
    clean_strain = np.where(valid_mask, strain, 0.0)

    # Оцениваем PSD Уэлча по чистому участку вокруг события
    i_ref0 = max(0, int(round((gps_event - 60.0 - t0) * fs)))
    i_ref1 = min(len(clean_strain), int(round((gps_event + 6.0 - t0) * fs)))
    if (i_ref1 - i_ref0) < int(16 * fs) or not np.all(valid_mask[i_ref0:i_ref1]):
        # Для 32-секундных файлов берём весь чистый сегмент до слияния
        i_ref0 = max(0, int(round((gps_event - 15.0 - t0) * fs)))
        i_ref1 = max(i_ref0 + int(8 * fs), int(round((gps_event - 1.0 - t0) * fs)))
        ref_seg = clean_strain[i_ref0:i_ref1]
        if not np.all(valid_mask[i_ref0:i_ref1]):
            ref_seg = clean_strain[valid_mask][:int(32 * fs)]
    else:
        ref_seg = clean_strain[i_ref0:i_ref1]

    nperseg = min(int(fftlength * fs), len(ref_seg) // 2)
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
    if not np.all(valid_mask[i0:i1]):
        return None
    seg = data[i0:i1]
    if np.std(seg) < 1e-12:
        return None
    return seg

def extract_normalized_spectrum(seg, fs, f_low, f_high, ref_psd_mean=None):
    window = np.hanning(len(seg))
    freqs = np.fft.rfftfreq(len(seg), d=1.0 / fs)
    psd = np.abs(np.fft.rfft(seg * window)) ** 2
    band = (freqs >= f_low) & (freqs <= f_high)
    f_b = freqs[band]
    norm = np.mean(psd[band]) if ref_psd_mean is None else ref_psd_mean
    return f_b, psd[band] / norm, np.mean(psd[band])

def fit_fabry_perot(f_b, M_spec, dt_echo):
    def model(f, R_amp, phi0):
        return gw_echo_power_modulation(f, R_amp, dt_echo, phi0)
    popt, pcov = curve_fit(
        model, f_b, M_spec,
        p0=[0.05, 0.0],
        bounds=([0.0, -np.pi], [1.0, np.pi]),
        maxfev=5000
    )
    return popt[0], popt[1], np.sqrt(np.diag(pcov))[0]

def analyze_event(cfg):
    ev_name = cfg["name"]
    M_f = cfg["M_final"]
    dt_echo = planck_echo_delay_estimate(M_f)
    # Адаптивная длительность окна (~10-11 циклов эха, но не менее 1.2 с)
    t_dur = max(1.2, round(10.0 * dt_echo, 2))
    offsets = {"H1": 0.0, "L1": cfg["l1_offset"]}

    print(f"\nAnalyzing {ev_name} ({cfg['run']}): M_f = {M_f} M_sun, dt_echo = {dt_echo:.4f} s, window = {t_dur:.2f} s")

    det_data = {}
    for det in ["H1", "L1"]:
        strain, t0, fs, gps = fetch_ligo_hdf5_cached(ev_name, det)
        whitened, vmask = whiten_strain_safe(strain, t0, fs, gps)
        det_data[det] = {"whitened": whitened, "valid": vmask, "t0": t0, "fs": fs, "gps": gps}

    t0_common = max(det_data["H1"]["t0"], det_data["L1"]["t0"])
    gps_event = det_data["H1"]["gps"]
    available_pre = (gps_event - t0_common) - (t_dur + 2.0)
    # Если файл короткий (32s), используем скользящее окно с шагом 0.1 с; для 4096s — неперекрывающиеся окна
    step = (t_dur + 0.05) if available_pre > 500.0 else 0.10
    max_wins = max(8, int(available_pre // step))


    bg_R = {"H1": [], "L1": [], "JOINT": []}
    bg_psd = {"H1": [], "L1": []}

    for idx in range(max_wins):
        win_base = gps_event - 2.0 - (idx + 1) * step
        if win_base < t0_common + 0.5:
            break
        segs = {
            det: crop_segment(det_data[det]["whitened"], det_data[det]["valid"],
                              det_data[det]["t0"], det_data[det]["fs"],
                              win_base + offsets[det], t_dur)
            for det in ["H1", "L1"]
        }
        if segs["H1"] is None or segs["L1"] is None:
            continue

        spec_pair = {}
        for det in ["H1", "L1"]:
            f_b, M_n, psd_m = extract_normalized_spectrum(
                segs[det], det_data[det]["fs"], cfg["f_low"], cfg["f_high"]
            )
            r_n, _, _ = fit_fabry_perot(f_b, M_n, dt_echo)
            bg_R[det].append(r_n)
            bg_psd[det].append(psd_m)
            spec_pair[det] = M_n

        M_j_bg = 0.5 * (spec_pair["H1"] + spec_pair["L1"])
        r_j_n, _, _ = fit_fabry_perot(f_b, M_j_bg, dt_echo)
        bg_R["JOINT"].append(r_j_n)

    for k in bg_R:
        bg_R[k] = np.array(bg_R[k])

    M_on = {}
    for det in ["H1", "L1"]:
        d = det_data[det]
        seg_on = crop_segment(d["whitened"], d["valid"], d["t0"], d["fs"],
                              gps_event + cfg["ringdown_pad"] + offsets[det], t_dur)
        f_b, M_obs, _ = extract_normalized_spectrum(
            seg_on, d["fs"], cfg["f_low"], cfg["f_high"], ref_psd_mean=np.mean(bg_psd[det])
        )
        M_on[det] = M_obs

    M_j_on = 0.5 * (M_on["H1"] + M_on["L1"])
    r_fit, phi_fit, r_err = fit_fabry_perot(f_b, M_j_on, dt_echo)
    p_val = float(np.mean(bg_R["JOINT"] >= r_fit))
    r_95 = float(np.percentile(bg_R["JOINT"], 95))
    r_upper = max(r_fit, r_95)

    return {
        "name": ev_name,
        "run": cfg["run"],
        "M_final": M_f,
        "dt_echo": dt_echo,
        "n_windows": len(bg_R["JOINT"]),
        "R_fit": r_fit,
        "R_err": r_err,
        "R_bg_mean": float(np.mean(bg_R["JOINT"])),
        "R_bg_std": float(np.std(bg_R["JOINT"])),
        "p_value": p_val,
        "R_upper": r_upper,
        "M_max": (1.0 + r_upper) ** 2,
        "bg_samples": bg_R["JOINT"],
    }

# ============================================================================
# 4. ЗАПУСК ПО ВСЕМУ КАТАЛОГУ И ЭКСПОРТ ТАБЛИЦЫ LATEX
# ============================================================================

catalog_results = [analyze_event(cfg) for cfg in EVENTS_CATALOG]

print("\n" + "=" * 95)
print("JOINT (H1+L1) CATALOG CONSTRAINTS ON PLANCKIAN CORE REFLECTIVITY:")
print("-" * 95)
print(f"{'Event':<10} | {'Run':<4} | {'M_f (M_sun)':<11} | {'dt_echo (s)':<11} | {'Windows':<7} | {'R_fit +/- err':<17} | {'p-val':<6} | {'R_upper(95%)':<12} | {'Max M(f)':<8}")
print("-" * 95)
for res in catalog_results:
    print(f"{res['name']:<10} | {res['run']:<4} | {res['M_final']:<11.1f} | {res['dt_echo']:<11.4f} | "
          f"{res['n_windows']:<7d} | {res['R_fit']:.4f} +/- {res['R_err']:.4f} | {res['p_value']:<6.3f} | "
          f"{res['R_upper']:<12.4f} | {res['M_max']:<8.4f}")
print("=" * 95)

# Генерация готового фрагмента LaTeX
latex_path = "simulations/ligo_echo_catalog_table.tex"
with open(latex_path, "w", encoding="utf-8") as tex:
    tex.write("\\begin{table}[htbp]\n\\centering\n")
    tex.write("\\caption{Multi-event Joint (H1+L1) constraints on Planckian core reflectivity $R_{\\mathrm{amp}}$ "
              "and Fabry--P\\'erot spectral modulation $M(f) \\le (1 + R_{\\mathrm{upper}})^2$ across LIGO/Virgo observing runs.}\n")
    tex.write("\\label{tab:ligo_echo_catalog}\n")
    tex.write("\\begin{tabular}{lccccccc}\n\\hline\n")
    tex.write("\\textbf{Event} & \\textbf{Run} & $M_f\\,(M_\\odot)$ & $\\Delta t_{\\mathrm{echo}}$ (s) & "
              "$R_{\\mathrm{fit}} \\pm \\sigma$ & $p$-value & $R_{\\mathrm{upper}}\\,(95\\%\\text{ CL})$ & $\\max M(f)$ \\\\\n\\hline\n")
    for res in catalog_results:
        tex.write(f"{res['name']} & {res['run']} & ${res['M_final']:.1f}$ & ${res['dt_echo']:.4f}$ & "
                  f"${res['R_fit']:.4f} \\pm {res['R_err']:.4f}$ & ${res['p_value']:.3f}$ & "
                  f"$\\mathbf{{{res['R_upper']:.4f}}}$ & $\\mathbf{{{res['M_max']:.4f}}}$ \\\\\n")
    tex.write("\\hline\n\\end{tabular}\n\\end{table}\n")
print(f"Saved LaTeX table: {latex_path}")

# ============================================================================
# 5. СРАВНИТЕЛЬНАЯ ВИЗУАЛИЗАЦИЯ КАТАЛОГА (PNG + PDF)
# ============================================================================

plt.rcParams.update({"font.size": 10})
fig, axes = plt.subplots(1, 2, figsize=(13, 5))

# Левая панель: Распределения фона и R_fit по всем событиям
colors = ["teal", "royalblue", "darkmagenta"]
bins = np.linspace(0, 0.25, 31)
for res, col in zip(catalog_results, colors):
    axes[0].hist(res["bg_samples"], bins=bins, density=True, alpha=0.35, color=col, edgecolor=col, lw=0.8,
                 label=f"{res['name']} bg (N={res['n_windows']})")
    axes[0].axvline(res["R_fit"], color=col, lw=2.0, ls="-",
                    label=f"{res['name']} $R_{{fit}}={res['R_fit']:.3f}$ (p={res['p_value']:.2f})")

axes[0].set_title("(a) Joint H1+L1 background & post-ringdown fits")
axes[0].set_xlabel("Reflection coefficient $R_{amp}$")
axes[0].set_ylabel("Probability density")
axes[0].legend(loc="upper right", fontsize=8.5)
axes[0].grid(True, alpha=0.25)

# Правая панель: Зависимость верхней границы R_upper (95% CL) от конечной массы ЧД
masses = [r["M_final"] for r in catalog_results]
r_uppers = [r["R_upper"] for r in catalog_results]
r_fits = [r["R_fit"] for r in catalog_results]
r_errs = [r["R_err"] for r in catalog_results]

axes[1].errorbar(masses, r_fits, yerr=r_errs, fmt="o", color="navy", capsize=4, label="Measured $R_{fit} \\pm \\sigma$")
axes[1].plot(masses, r_uppers, "s--", color="crimson", lw=1.8, markersize=7, label="95% CL upper bound $R_{upper}$")
for res in catalog_results:
    axes[1].annotate(f"{res['name']}\n($R_{{95}}={res['R_upper']:.3f}$)",
                     xy=(res["M_final"], res["R_upper"]),
                     xytext=(0, 10), textcoords="offset points", ha="center", fontsize=8.5)

axes[1].set_title("(b) Observational upper bounds vs. remnant black hole mass")
axes[1].set_xlabel("Remnant black hole mass $M_f\\,(M_\\odot)$")
axes[1].set_ylabel("Reflection coefficient $R_{amp}$")
axes[1].set_xlim(40, 160)
axes[1].set_ylim(0, 0.22)
axes[1].legend(loc="upper left", fontsize=9)
axes[1].grid(True, alpha=0.25)

plt.tight_layout()
plt.savefig("simulations/ligo_echo_catalog.png", dpi=300)
plt.savefig("simulations/ligo_echo_catalog.pdf")
print("Saved catalog plots: simulations/ligo_echo_catalog.png and .pdf")
plt.show()
