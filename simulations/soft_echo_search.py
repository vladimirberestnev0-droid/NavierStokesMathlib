import os
import io
import h5py
import numpy as np
import matplotlib.pyplot as plt
from gwosc.datasets import event_gps
from gwosc.locate import get_event_urls
from scipy.signal import welch
from scipy.interpolate import interp1d
from scipy.optimize import curve_fit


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


def viscous_echo_reflectivity(f_hz, M_solar, alpha, R0=1.0):
    G = 6.67430e-11
    c = 2.99792458e8
    M_sun = 1.98847e30
    m_planck = 2.176434e-8
    M = M_solar * M_sun
    t_g = G * M / c**3
    gamma_visc = alpha * (16.0 * np.pi / 3.0) * np.log(M / m_planck)
    return R0 * np.exp(-gamma_visc * ((2.0 * np.pi * f_hz * t_g) ** 2))


def load_cached_hdf5(event, detector, cache_dir="simulations/cache"):
    gps = event_gps(event)
    urls = get_event_urls(event, detector=detector, format="hdf5")
    url = next((u for u in urls if "4096" in u), urls[0])
    fname = os.path.join(cache_dir, url.split("/")[-1])
    with open(fname, "rb") as fp:
        raw_bytes = fp.read()
    with h5py.File(io.BytesIO(raw_bytes), "r") as f:
        strain = f["strain"]["Strain"][:]
        t0 = f["meta"]["GPSstart"][()]
        dt = f["strain"]["Strain"].attrs["Xspacing"]
    return strain, t0, 1.0 / dt, gps


def whiten_strain(strain, t0, fs, gps_event, fftlength=4.0):
    valid_mask = np.isfinite(strain)
    clean_strain = np.where(valid_mask, strain, 0.0)
    i_ref0 = max(0, int(round((gps_event - 60.0 - t0) * fs)))
    i_ref1 = min(len(clean_strain), int(round((gps_event + 6.0 - t0) * fs)))
    ref_seg = clean_strain[i_ref0:i_ref1]
    nperseg = min(int(fftlength * fs), len(ref_seg) // 2)
    freqs_psd, psd = welch(ref_seg, fs=fs, nperseg=nperseg)
    psd_interp = interp1d(freqs_psd, psd, bounds_error=False, fill_value="extrapolate")
    n = len(clean_strain)
    freqs_fft = np.fft.rfftfreq(n, d=1.0 / fs)
    hf = np.fft.rfft(clean_strain)
    norm = np.sqrt(np.maximum(psd_interp(freqs_fft), 1e-50) * fs / 2.0)
    return np.fft.irfft(hf / norm, n=n), valid_mask


def crop_segment(data, valid_mask, t_start_file, fs, seg_start, duration):
    i0 = int(round((seg_start - t_start_file) * fs))
    i1 = i0 + int(round(duration * fs))
    if i0 < 0 or i1 > len(data) or not np.all(valid_mask[i0:i1]):
        return None
    seg = data[i0:i1]
    return seg if np.std(seg) >= 1e-12 else None


def extract_band_spectrum(seg, fs, f_low, f_high, ref_mean=None):
    win = np.hanning(len(seg))
    freqs = np.fft.rfftfreq(len(seg), d=1.0 / fs)
    psd = np.abs(np.fft.rfft(seg * win)) ** 2
    band = (freqs >= f_low) & (freqs <= f_high)
    norm = np.mean(psd[band]) if ref_mean is None else ref_mean
    return freqs[band], psd[band] / norm, np.mean(psd[band])


def fit_fp(f_b, M_spec, dt_echo):
    popt, pcov = curve_fit(
        lambda f, r, p: gw_echo_power_modulation(f, r, dt_echo, p),
        f_b, M_spec, p0=[0.05, 0.0], bounds=([0.0, -np.pi], [1.0, np.pi]), maxfev=5000
    )
    return popt[0], np.sqrt(np.diag(pcov))[0]


def run_step2_soft_echo():
    # Узкая низкочастотная полоса "мягкого эха" [25, 65] Гц, где вязкое затухание минимально
    F_LOW, F_HIGH = 25.0, 65.0
    catalog = [
        {"name": "GW150914", "run": "O1",  "M_f": 62.0,  "l1_offset": -0.0069, "pad": 0.05, "col": "teal"},
        {"name": "GW170814", "run": "O2",  "M_f": 53.2,  "l1_offset": -0.0080, "pad": 0.05, "col": "royalblue"},
        {"name": "GW190521", "run": "O3a", "M_f": 142.0, "l1_offset": -0.0050, "pad": 0.08, "col": "darkmagenta"},
    ]

    print("=" * 92)
    print(f"ЭТАП 2: УЗКОПОЛОСНЫЙ ПОИСК МЯГКОГО ЭХА ({F_LOW:.0f}–{F_HIGH:.0f} Гц) НА РЕАЛЬНЫХ ДАННЫХ LIGO (H1+L1)")
    print("-" * 92)
    print(f"{'Event':<10} | {'M_f':<6} | {'Win':<5} | {'R_soft +/- err':<17} | {'p-val':<6} | {'R_95(soft)':<10} | {'alpha_min(soft)':<15}")
    print("-" * 92)

    results = []
    alphas_grid = np.linspace(0.01, 5.0, 2000)

    for cfg in catalog:
        dt_echo = planck_echo_delay_estimate(cfg["M_f"])
        t_dur = max(1.5, round(12.0 * dt_echo, 2))
        offsets = {"H1": 0.0, "L1": cfg["l1_offset"]}

        det_data = {}
        for det in ["H1", "L1"]:
            strain, t0, fs, gps = load_cached_hdf5(cfg["name"], det)
            w_strain, vmask = whiten_strain(strain, t0, fs, gps)
            det_data[det] = {"w": w_strain, "v": vmask, "t0": t0, "fs": fs, "gps": gps}

        t0_com = max(det_data["H1"]["t0"], det_data["L1"]["t0"])
        gps_ev = det_data["H1"]["gps"]
        step = t_dur + 0.05
        max_wins = int(((gps_ev - t0_com) - (step + 2.0)) // step)

        bg_R, bg_psd = [], {"H1": [], "L1": []}
        for idx in range(max_wins):
            w_base = gps_ev - 2.0 - (idx + 1) * step
            if w_base < t0_com + 0.5:
                break
            segs = {
                det: crop_segment(det_data[det]["w"], det_data[det]["v"],
                                  det_data[det]["t0"], det_data[det]["fs"],
                                  w_base + offsets[det], t_dur)
                for det in ["H1", "L1"]
            }
            if segs["H1"] is None or segs["L1"] is None:
                continue
            sp = {}
            for det in ["H1", "L1"]:
                fb, mn, pm = extract_band_spectrum(segs[det], det_data[det]["fs"], F_LOW, F_HIGH)
                bg_psd[det].append(pm)
                sp[det] = mn
            r_bg, _ = fit_fp(fb, 0.5 * (sp["H1"] + sp["L1"]), dt_echo)
            bg_R.append(r_bg)

        bg_R = np.array(bg_R)
        M_on = {}
        for det in ["H1", "L1"]:
            d = det_data[det]
            seg_on = crop_segment(d["w"], d["v"], d["t0"], d["fs"],
                                  gps_ev + cfg["pad"] + offsets[det], t_dur)
            fb, mobs, _ = extract_band_spectrum(seg_on, d["fs"], F_LOW, F_HIGH, ref_mean=np.mean(bg_psd[det]))
            M_on[det] = mobs

        r_fit, r_err = fit_fp(fb, 0.5 * (M_on["H1"] + M_on["L1"]), dt_echo)
        p_val = float(np.mean(bg_R >= r_fit))
        r_upper = max(r_fit, float(np.percentile(bg_R, 95)))

        f_band = np.linspace(F_LOW, F_HIGH, 200)
        r_eff = np.array([np.sqrt(np.mean(viscous_echo_reflectivity(f_band, cfg["M_f"], a) ** 2)) for a in alphas_grid])
        v_idx = np.where(r_eff <= r_upper)[0]
        a_min_soft = float(alphas_grid[v_idx[0]]) if len(v_idx) > 0 else np.nan

        print(f"{cfg['name']:<10} | {cfg['M_f']:<6.1f} | {len(bg_R):<5d} | "
              f"{r_fit:.4f} +/- {r_err:.4f} | {p_val:<6.3f} | {r_upper:<10.4f} | alpha >= {a_min_soft:<7.3f}")

        results.append({
            "name": cfg["name"], "M_f": cfg["M_f"], "bg": bg_R,
            "r_fit": r_fit, "r_err": r_err, "p_val": p_val,
            "r_upper": r_upper, "a_min": a_min_soft, "col": cfg["col"]
        })

    print("=" * 92)

    os.makedirs("figures", exist_ok=True)
    fig, axes = plt.subplots(1, 2, figsize=(13, 5), dpi=150)

    bins = np.linspace(0, 0.45, 31)
    for res in results:
        axes[0].hist(res["bg"], bins=bins, density=True, alpha=0.35, color=res["col"],
                     label=f"{res['name']} soft-bg (N={len(res['bg'])})")
        axes[0].axvline(res["r_fit"], color=res["col"], lw=2.0,
                        label=f"{res['name']} $R_{{soft}}={res['r_fit']:.3f}$ (p={res['p_val']:.2f})")

    axes[0].set_title(f"(a) Узкополосный поиск мягкого эха ({F_LOW:.0f}–{F_HIGH:.0f} Гц)")
    axes[0].set_xlabel("Амплитуда мягкого отражения $R_{\\mathrm{soft}}$")
    axes[0].set_ylabel("Плотность вероятности")
    axes[0].legend(fontsize=8.5, loc="upper right")
    axes[0].grid(True, alpha=0.25)

    # Сравнение границ alpha_min: широкополосный поиск vs мягкое окно 25-65 Гц
    broad_a = [0.090, 0.120, 0.035]
    soft_a = [r["a_min"] for r in results]
    x_pos = np.arange(len(results))
    w = 0.35
    axes[1].bar(x_pos - w / 2, broad_a, width=w, color="slategray", label="Широкая полоса (40–300 Гц)")
    axes[1].bar(x_pos + w / 2, soft_a, width=w, color="crimson", label="Окно мягкого эха (25–65 Гц)")
    axes[1].axhline(1.0, color="darkgreen", ls="--", lw=1.5, label="Теоретический порог Lean 4 ($\\alpha \\geq 1$)")

    axes[1].set_xticks(x_pos)
    axes[1].set_xticklabels([r["name"] for r in results])
    axes[1].set_ylabel("Нижний предел 1-петлевой константы $\\alpha_{\\min}$")
    axes[1].set_title("(b) Усиление нижней границы $\\alpha_{\\min}$ в окне мягкого эха")
    axes[1].set_ylim(0, 1.35)
    axes[1].legend(fontsize=8.5, loc="upper right")
    axes[1].grid(True, axis="y", alpha=0.25)

    plt.tight_layout()
    plt.savefig("figures/soft_echo_search.png", dpi=300)
    plt.savefig("figures/soft_echo_search.pdf")
    print("Графики Этапа 2 сохранены: figures/soft_echo_search.png и .pdf")


if __name__ == "__main__":
    run_step2_soft_echo()

