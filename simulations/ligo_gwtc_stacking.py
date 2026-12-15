import os
import h5py
import requests
import numpy as np
import matplotlib.pyplot as plt
from gwosc.datasets import event_gps
from gwosc.locate import get_event_urls
from scipy.signal import welch
from scipy.interpolate import interp1d

# 16 событий BBH из каталогов GWTC-1, GWTC-2, GWTC-3 с параметрами (M_f, chi_f) по данным LIGO/Virgo
GWTC_CATALOG = [
    {"name": "GW150914",        "M_f": 62.0,  "chi_f": 0.68},
    {"name": "GW151226",        "M_f": 20.8,  "chi_f": 0.74},
    {"name": "GW170104",        "M_f": 48.7,  "chi_f": 0.64},
    {"name": "GW170608",        "M_f": 18.0,  "chi_f": 0.69},
    {"name": "GW170729",        "M_f": 80.3,  "chi_f": 0.81},
    {"name": "GW170809",        "M_f": 56.4,  "chi_f": 0.70},
    {"name": "GW170814",        "M_f": 53.2,  "chi_f": 0.72},
    {"name": "GW170818",        "M_f": 59.8,  "chi_f": 0.67},
    {"name": "GW170823",        "M_f": 65.6,  "chi_f": 0.71},
    {"name": "GW190412",        "M_f": 37.3,  "chi_f": 0.67},
    {"name": "GW190519_153544", "M_f": 101.0, "chi_f": 0.79},
    {"name": "GW190521",        "M_f": 142.0, "chi_f": 0.72},
    {"name": "GW190602_175927", "M_f": 110.0, "chi_f": 0.70},
    {"name": "GW190706_222641", "M_f": 99.0,  "chi_f": 0.78},
    {"name": "GW190828_063405", "M_f": 54.9,  "chi_f": 0.75},
    {"name": "GW200129_065458", "M_f": 60.2,  "chi_f": 0.73},
]

def kerr_planck_echo_delay(M_solar, chi_f):
    """
    Точная планковская задержка эха в метрике вращающейся чёрной дыры Керра
    (формула Кардозу — Франца — Пани с учётом спинового фактора).
    """
    G, c, M_sun, m_P = 6.67430e-11, 2.99792458e8, 1.98847e30, 2.176434e-8
    M = M_solar * M_sun
    t_g = G * M / c**3
    spin_factor = 1.0 + 1.0 / np.sqrt(1.0 - chi_f**2)
    return 2.0 * t_g * spin_factor * np.log(M / m_P)

def viscous_reflectivity(f_hz, M_solar, alpha, R0=1.0):
    G, c, M_sun, m_P = 6.67430e-11, 2.99792458e8, 1.98847e30, 2.176434e-8
    M = M_solar * M_sun
    t_g = G * M / c**3
    gamma_visc = alpha * (16.0 * np.pi / 3.0) * np.log(M / m_P)
    return R0 * np.exp(-gamma_visc * ((2.0 * np.pi * f_hz * t_g) ** 2))

def phase_invariant_echo_amplitude(x_vals, M_spec):
    """
    Фазово-инвариантная оценка амплитуды R модуляции M(x) = 1 + R^2 + 2 R cos(2 pi x + phi_0)
    через ортогональную проекцию на cos(2 pi x) и sin(2 pi x) (не зависит от неизвестной фазы phi_0).
    """
    y = M_spec - 1.0
    c_cos = np.mean(y * np.cos(2.0 * np.pi * x_vals))
    c_sin = np.mean(y * np.sin(2.0 * np.pi * x_vals))
    # Поскольку среднее от 2 R cos(2 pi x + phi_0) * cos(2 pi x) равно R cos(phi_0),
    # модуль комплексной амплитуды равен sqrt(c_cos^2 + c_sin^2)
    return float(np.sqrt(c_cos**2 + c_sin**2))

def fetch_strain_cached(event, detector, cache_dir="simulations/cache"):
    os.makedirs(cache_dir, exist_ok=True)
    gps = event_gps(event)
    urls = get_event_urls(event, detector=detector, format="hdf5")
    cached_4096 = next(
        (u for u in urls if "4096" in u and os.path.exists(os.path.join(cache_dir, u.split("/")[-1]))),
        None
    )
    url = cached_4096 if cached_4096 else next((u for u in urls if "32sec" in u), urls[0])
    fname = os.path.join(cache_dir, url.split("/")[-1])
    if not os.path.exists(fname):
        resp = requests.get(url, timeout=30)
        resp.raise_for_status()
        with open(fname, "wb") as fp:
            fp.write(resp.content)
    with h5py.File(fname, "r") as f:
        strain = f["strain"]["Strain"][:]
        t0 = f["meta"]["GPSstart"][()]
        dt = f["strain"]["Strain"].attrs["Xspacing"]
    return strain, t0, 1.0 / dt, gps


def whiten_offsource(strain, t0, fs, gps_event, fftlength=4.0):
    """
    Строгое отбеливание (whitening) по шумовому отрезку ДО слияния [gps - 62s, gps - 2s],
    полностью исключающее попадание самого сигнала GW в оценку PSD.
    """
    vmask = np.isfinite(strain)
    clean = np.where(vmask, strain, 0.0)
    i0 = max(0, int(round((gps_event - 62.0 - t0) * fs)))
    i1 = max(i0 + int(8 * fs), int(round((gps_event - 2.0 - t0) * fs)))
    ref = clean[i0:i1]
    nperseg = min(int(fftlength * fs), max(256, len(ref) // 2))
    f_psd, psd = welch(ref, fs=fs, nperseg=nperseg)
    psd_fn = interp1d(f_psd, psd, bounds_error=False, fill_value="extrapolate")
    n = len(clean)
    freqs = np.fft.rfftfreq(n, d=1.0 / fs)
    hf = np.fft.rfft(clean)
    norm = np.sqrt(np.maximum(psd_fn(freqs), 1e-50) * fs / 2.0)
    return np.fft.irfft(hf / norm, n=n), vmask

def get_segment(data, vmask, t0, fs, start_t, dur):
    i0 = int(round((start_t - t0) * fs))
    i1 = i0 + int(round(dur * fs))
    if i0 < 0 or i1 > len(data) or not np.all(vmask[i0:i1]):
        return None
    seg = data[i0:i1]
    return seg if np.std(seg) >= 1e-12 else None

def extract_band_x(seg, fs, dt_echo, f_low=25.0, f_high=160.0, ref_mean=None):
    win = np.hanning(len(seg))
    freqs = np.fft.rfftfreq(len(seg), d=1.0 / fs)
    psd = np.abs(np.fft.rfft(seg * win)) ** 2
    mask = (freqs >= f_low) & (freqs <= f_high)
    p_band = psd[mask]
    norm = np.mean(p_band) if ref_mean is None else ref_mean
    return freqs[mask] * dt_echo, p_band / norm, norm

def run_strict_gwtc_stacking():
    print("=" * 94)
    print("СТРОГИЙ ФАЗОВО-ИНВАРИАНТНЫЙ СТЭКИНГ КАТАЛОГА LIGO (КЕРР + OFF-SOURCE PSD)")
    print("-" * 94)

    n_bg_trials = 200
    on_R_sq_list = []
    bg_R_sq_pool = []
    used_events = []

    for ev in GWTC_CATALOG:
        name, M_f, chi_f = ev["name"], ev["M_f"], ev["chi_f"]
        dt_echo = kerr_planck_echo_delay(M_f, chi_f)
        t_dur = max(1.2, round(12.0 * dt_echo, 2))
        try:
            det_d = {}
            for det in ["H1", "L1"]:
                st, t0, fs, gps = fetch_strain_cached(name, det)
                w_st, vm = whiten_offsource(st, t0, fs, gps)
                det_d[det] = {"w": w_st, "v": vm, "t0": t0, "fs": fs, "gps": gps}
        except Exception as e:
            print(f"   [Skip] {name}: ({e})")
            continue

        t0_com = max(det_d["H1"]["t0"], det_d["L1"]["t0"])
        gps_ev = det_d["H1"]["gps"]
        avail = (gps_ev - t0_com) - (t_dur + 2.5)
        step = (t_dur + 0.05) if avail > 500.0 else 0.08
        max_w = int(avail // step)

        ev_bg_r2 = []
        bg_means = {"H1": [], "L1": []}
        for idx in range(max_w):
            if len(ev_bg_r2) >= n_bg_trials:
                break
            wb = gps_ev - 2.5 - (idx + 1) * step
            if wb < t0_com + 0.5:
                break
            s_h1 = get_segment(det_d["H1"]["w"], det_d["H1"]["v"], det_d["H1"]["t0"], det_d["H1"]["fs"], wb, t_dur)
            s_l1 = get_segment(det_d["L1"]["w"], det_d["L1"]["v"], det_d["L1"]["t0"], det_d["L1"]["fs"], wb - 0.006, t_dur)
            if s_h1 is None or s_l1 is None:
                continue
            xh1, sph1, mh1 = extract_band_x(s_h1, det_d["H1"]["fs"], dt_echo)
            xl1, spl1, ml1 = extract_band_x(s_l1, det_d["L1"]["fs"], dt_echo)
            bg_means["H1"].append(mh1)
            bg_means["L1"].append(ml1)
            r_bg = phase_invariant_echo_amplitude(xh1, 0.5 * (sph1 + spl1))
            ev_bg_r2.append(r_bg**2)

        if len(ev_bg_r2) < 50:
            print(f"   [Skip] {name}: мало окон ({len(ev_bg_r2)})")
            continue

        offsets = {"H1": 0.05, "L1": 0.044}
        sp_on = {}
        for det in ["H1", "L1"]:
            d = det_d[det]
            seg_on = get_segment(d["w"], d["v"], d["t0"], d["fs"], gps_ev + offsets[det], t_dur)
            x_on, sp, _ = extract_band_x(seg_on, d["fs"], dt_echo, ref_mean=np.mean(bg_means[det]))
            sp_on[det] = sp

        r_on = phase_invariant_echo_amplitude(x_on, 0.5 * (sp_on["H1"] + sp_on["L1"]))
        p_ev = float(np.mean(np.array(ev_bg_r2) >= r_on**2))
        print(f"   [OK] {name:<16} | M_f={M_f:<5.1f} | chi_f={chi_f:.2f} | dt_Kerr={dt_echo:.4f}s | R={r_on:.4f} (p={p_ev:.2f})")

        on_R_sq_list.append(r_on**2)
        bg_R_sq_pool.append(ev_bg_r2)
        used_events.append(ev)

    N_ev = len(used_events)
    # Некогерентная (фазово-инвариантная) статистика мощности стэка: R_rms = sqrt(mean(R_i^2))
    R_rms_on = float(np.sqrt(np.mean(on_R_sq_list)))

    rng = np.random.default_rng(42)
    n_ens = 1000
    bg_rms_dist = []
    for _ in range(n_ens):
        sample_r2 = [bg_R_sq_pool[i][rng.integers(0, len(bg_R_sq_pool[i]))] for i in range(N_ev)]
        bg_rms_dist.append(np.sqrt(np.mean(sample_r2)))
    bg_rms_dist = np.array(bg_rms_dist)

    p_val_stack = float(np.mean(bg_rms_dist >= R_rms_on))
    R_rms_upper = max(R_rms_on, float(np.percentile(bg_rms_dist, 95)))

    # Нижняя граница на 1-петлевую квантовую вязкость горизонта alpha (95% CL)
    alphas_grid = np.linspace(0.01, 5.0, 2000)
    f_eval = np.linspace(25.0, 160.0, 200)
    pred_rms_vs_alpha = []
    for a in alphas_grid:
        r2_evs = [
            np.mean(viscous_reflectivity(f_eval, ev["M_f"], a, R0=1.0) ** 2)
            for ev in used_events
        ]
        pred_rms_vs_alpha.append(np.sqrt(np.mean(r2_evs)))
    pred_rms_vs_alpha = np.array(pred_rms_vs_alpha)
    v_idx = np.where(pred_rms_vs_alpha <= R_rms_upper)[0]
    alpha_min_stack = float(alphas_grid[v_idx[0]]) if len(v_idx) > 0 else np.nan

    print("-" * 94)
    print(f"СТРОГИЙ ИТОГ СТЭКИНГА ПО {N_ev} СОБЫТИЯМ LIGO (МЕТРИКА КЕРРА, OFF-SOURCE PSD):")
    print(f"   Наблюдаемая RMS-амплитуда эха    R_rms_on = {R_rms_on:.4f}")
    print(f"   Фоновое ожидание ансамбля        <R_bg>   = {np.mean(bg_rms_dist):.4f} +/- {np.std(bg_rms_dist):.4f}")
    print(f"   Совокупное p-value ансамбля      p-value  = {p_val_stack:.3f}")
    print(f"   Верхний предел отражения (95%)   R_upper  = {R_rms_upper:.4f}")
    print(f"   Нижний предел вязкости горизонта alpha    >= {alpha_min_stack:.3f} (95% CL)")
    print("=" * 94)

    os.makedirs("figures", exist_ok=True)
    fig, axes = plt.subplots(1, 2, figsize=(13, 5), dpi=150)

    ev_names = [e["name"] for e in used_events]
    r_singles = np.sqrt(on_R_sq_list)
    axes[0].barh(ev_names, r_singles, color="steelblue", alpha=0.85, label="Индивидуальное $R_i$ (Керр)")
    axes[0].axvline(R_rms_on, color="darkgreen", lw=2.0, label=f"Ансамбль $R_{{rms}} = {R_rms_on:.4f}$")
    axes[0].axvline(R_rms_upper, color="crimson", ls="--", lw=1.8, label=f"95% CL предел $R_{{upper}} = {R_rms_upper:.4f}$")
    axes[0].set_title(f"(a) Фазово-инвариантная амплитуда эха по {N_ev} событиям GWTC")
    axes[0].set_xlabel("Амплитуда отражения $R_i$")
    axes[0].tick_params(axis="y", labelsize=8)
    axes[0].legend(fontsize=8.2, loc="lower right")
    axes[0].grid(True, axis="x", alpha=0.25)

    axes[1].hist(bg_rms_dist, bins=30, density=True, color="teal", alpha=0.55, edgecolor="black",
                 label=f"Фоновый ансамбль стэков (N={n_ens})")
    axes[1].axvline(R_rms_on, color="darkgreen", lw=2.2,
                    label=f"Наблюдаемое $R_{{rms}} = {R_rms_on:.4f}$ (p={p_val_stack:.2f})")
    axes[1].axvline(R_rms_upper, color="crimson", ls="--", lw=1.8,
                    label=f"95% CL предел ($\\alpha \\geq {alpha_min_stack:.2f}$)")
    axes[1].set_title("(b) Распределение ансамбля и граница вязкости горизонта $\\alpha$")
    axes[1].set_xlabel("Среднеквадратичная амплитуда $R_{\\mathrm{rms}}$")
    axes[1].set_ylabel("Плотность вероятности")
    axes[1].legend(fontsize=8.2, loc="upper right")
    axes[1].grid(True, alpha=0.25)

    plt.tight_layout()
    plt.savefig("figures/ligo_gwtc_stacking.png", dpi=300)
    plt.savefig("figures/ligo_gwtc_stacking.pdf")
    print("Строгие графики стэкинга сохранены: figures/ligo_gwtc_stacking.png и .pdf")

if __name__ == "__main__":
    run_strict_gwtc_stacking()
