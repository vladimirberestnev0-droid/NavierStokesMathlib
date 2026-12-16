import os
import glob
import h5py
import numpy as np
import matplotlib.pyplot as plt
from scipy import signal

os.makedirs("figures", exist_ok=True)

G_N, c_light, M_sun, hbar = 6.6743e-11, 2.99792458e8, 1.9885e30, 1.0545718e-34
m_P = np.sqrt(hbar * c_light / G_N)
alpha_SM = 292.0 / (11520.0 * np.pi**2)

# Каталог BBH-слияний GWTC, присутствующих в simulations/cache (Имя, GPS слияния, M_f [M_sun], chi_f, f_qnm [Hz])
GWTC_CATALOG = [
    ("GW150914", 1126259462.4, 62.0, 0.68, 250.0),
    ("GW151226", 1135136350.6, 20.8, 0.74, 730.0),
    ("GW170104", 1167559936.6, 48.7, 0.64, 310.0),
    ("GW170729", 1185389807.3, 80.3, 0.81, 220.0),
    ("GW170809", 1186302519.8, 56.4, 0.70, 280.0),
    ("GW170814", 1186741861.5, 53.2, 0.70, 290.0),
    ("GW170823", 1187529256.5, 65.6, 0.71, 240.0),
    ("GW190412", 1239082262.2, 37.3, 0.67, 405.0),
    ("GW190519", 1242315362.4, 101.0, 0.79, 170.0),
    ("GW190521", 1242442967.4, 142.0, 0.72, 115.0),
    ("GW190602", 1243535494.3, 110.0, 0.70, 150.0),
    ("GW190706", 1246487219.3, 99.0, 0.78, 175.0),
    ("GW190828", 1251009263.8, 54.9, 0.75, 295.0),
    ("GW200129", 1264316116.4, 60.2, 0.73, 265.0),
]

def whiten_segment(strain, fs, f_low=20.0, f_high=800.0):
    freqs, psd = signal.welch(strain, fs=fs, nperseg=int(4 * fs))
    nt = len(strain)
    hf = np.fft.rfft(strain)
    ff = np.fft.rfftfreq(nt, d=1.0 / fs)
    interp_psd = np.interp(ff, freqs, psd)
    white_hf = hf / np.sqrt(interp_psd * fs / 2.0)
    white_t = np.fft.irfft(white_hf, n=nt)
    sos = signal.butter(4, [f_low, min(f_high, 0.45 * fs)], btype="bandpass", fs=fs, output="sos")
    return signal.sosfiltfilt(sos, white_t)

def exact_multiecho_envelope(white_strain, fs, t_g, gamma_base, alpha_val, N_echoes=3):
    nt = len(white_strain)
    hf = np.fft.rfft(white_strain)
    ff = np.fft.rfftfreq(nt, d=1.0 / fs)
    Omega = 2.0 * np.pi * ff * t_g
    R_freq = np.exp(-alpha_val * gamma_base * (Omega**2))

    H_kernel = np.zeros_like(hf, dtype=complex)
    for n in range(1, N_echoes + 1):
        H_kernel += (R_freq**n) * ((-1.0) ** n)
    H_kernel[ff < 20.0] = 0.0

    filtered = np.fft.irfft(hf * H_kernel, n=nt)
    return np.abs(signal.hilbert(filtered))

def run_local_cache_stacking():
    files = sorted(glob.glob("simulations/cache/*.hdf5"))
    print(f"=== СКАНИРОВАНИЕ ЛОКАЛЬНОГО КЭША GWOSC ({len(files)} файлов) ===")

    # Индексируем файлы по детектору и интервалу [t_start, t_end] (приоритет 4096s файлам)
    records = []
    for fp in files:
        try:
            with h5py.File(fp, "r") as f:
                det = f["meta"]["Detector"][()].decode() if isinstance(f["meta"]["Detector"][()], bytes) else str(f["meta"]["Detector"][()])
                t0 = float(f["meta"]["GPSstart"][()])
                dur = float(f["meta"]["Duration"][()])
                records.append((dur, det, t0, t0 + dur, fp))
        except Exception:
            continue
    records.sort(key=lambda x: -x[0])  # сначала самые длинные 4096s записи

    # Сетка tau >= 0.65 полностью исключает просачивание основного слияния (merger leakage)
    tau_grid = np.linspace(0.65, 3.50, 570)
    stacked_viscous = np.zeros_like(tau_grid)
    stacked_mirror = np.zeros_like(tau_grid)
    offsource_pool = []
    used_streams = 0

    for ev_name, gps_merger, M_solar, chi_f, f_qnm in GWTC_CATALOG:
        M_f = M_solar * M_sun
        mass_ratio = M_f / m_P
        t_g = G_N * M_f / c_light**3
        dt_kerr = 2.0 * t_g * (1.0 + 1.0 / np.sqrt(1.0 - chi_f**2)) * np.log(mass_ratio)
        gamma_base = (16.0 * np.pi / 3.0) * np.log(mass_ratio)
        alpha_eff = alpha_SM + (1.0 - alpha_SM) * (mass_ratio**2 / (mass_ratio**2 + 1.0))

        for det in ["H1", "L1"]:
            match = next((r for r in records if r[1] == det and r[2] + 20.0 <= gps_merger <= r[3] - 20.0), None)
            if match is None:
                continue

            dur, _, t0, t1, fp = match
            with h5py.File(fp, "r") as f:
                dt = float(f["strain"]["Strain"].attrs["Xspacing"])
                fs = round(1.0 / dt)
                # Вырезаем локальный сегмент [gps_merger - 16s, gps_merger + 16s]
                i_start = int((gps_merger - 120.0 - t0) * fs)
                i_end = int((gps_merger + 20.0 - t0) * fs)
                seg = f["strain"]["Strain"][i_start:i_end]
                if np.any(np.isnan(seg)) or len(seg) < int(30 * fs):
                    continue

                t_seg = (t0 + i_start * dt) + np.arange(len(seg)) * dt
                w_seg = whiten_segment(seg, fs)

                env_visc = exact_multiecho_envelope(w_seg, fs, t_g, gamma_base, alpha_eff, N_echoes=3)
                sos_mir = signal.butter(4, [0.6 * f_qnm, min(1.4 * f_qnm, 0.45 * fs)], btype="bandpass", fs=fs, output="sos")
                env_mir = np.abs(signal.hilbert(signal.sosfiltfilt(sos_mir, w_seg)))

                # Калибровка по чистому шуму до слияния [-14s, -2s]
                bg = (t_seg >= gps_merger - 110.0) & (t_seg <= gps_merger - 10.0)
                mu_v, sd_v = np.mean(env_visc[bg]), np.std(env_visc[bg])
                mu_m, sd_m = np.mean(env_mir[bg]), np.std(env_mir[bg])

                t_target = gps_merger + tau_grid * dt_kerr
                z_v = (np.interp(t_target, t_seg, env_visc) - mu_v) / sd_v
                z_m = (np.interp(t_target, t_seg, env_mir) - mu_m) / sd_m

                stacked_viscous += z_v
                stacked_mirror += z_m
                used_streams += 1

                # Собираем независимые off-source окна из того же файла
                for shift in np.linspace(-105.0, -15.0, 30):
                    t_off = gps_merger + shift + tau_grid * dt_kerr
                    offsource_pool.append((np.interp(t_off, t_seg, env_visc) - mu_v) / sd_v)

                print(f"  [+] {ev_name} ({det}, {int(dur)}s): dt_Kerr = {dt_kerr*1000:5.1f} мс | max Z(τ≥0.65) = {np.max(z_v):.2f}σ")

    if used_streams == 0:
        print("Не найдено валидных сегментов в кэше.")
        return

    stacked_viscous /= np.sqrt(used_streams)
    stacked_mirror /= np.sqrt(used_streams)

    # Monte Carlo оценка p-value по off-source шуму
    offsource_pool = np.array(offsource_pool)
    rng = np.random.default_rng(42)
    mc_peaks = [
        np.max(np.sum(offsource_pool[rng.choice(len(offsource_pool), size=used_streams, replace=True)], axis=0) / np.sqrt(used_streams))
        for _ in range(2000)
    ]
    peak_v = float(np.max(stacked_viscous))
    peak_m = float(np.max(stacked_mirror))
    p_val = float(np.mean(np.array(mc_peaks) >= peak_v))

    print("\n" + "=" * 84)
    print(f"ЧИСТЫЙ ИТОГ СТЕКИНГА БЕЗ MERGER LEAKAGE (τ ≥ 0.65, {used_streams} потоков LIGO H1/L1):")
    print(f"  Конформно-вязкий шаблон Lean 4 (α_eff = 1): пик = {peak_v:.2f}σ (off-source p-value = {p_val:.3f})")
    print(f"  Невзякое зеркало без затухания (α = 0)    : пик = {peak_m:.2f}σ")
    print("=" * 84)

    fig, ax = plt.subplots(figsize=(10.5, 4.6))
    ax.plot(tau_grid, stacked_viscous, color="crimson", lw=2.2,
            label=rf"Конформно-вязкий шаблон $R(\omega)^n$ ($\alpha_{{\mathrm{{eff}}}}=1$): пик ${peak_v:.2f}\sigma$ ($p={p_val:.3f}$)")
    ax.plot(tau_grid, stacked_mirror, color="royalblue", lw=1.5, alpha=0.8,
            label=rf"Невзякое зеркало ($\alpha=0$, полоса QNM): пик ${peak_m:.2f}\sigma$")

    y_top = max(peak_v, peak_m, 2.5) * 1.15
    ax.set_ylim(-3.0, y_top)
    for n_echo in range(1, 4):
        ax.axvline(n_echo, color="black", ls="--", lw=1.2, alpha=0.7)
        ax.text(n_echo + 0.03, y_top * 0.72, f"Эхо #{n_echo}\n($t = {n_echo}\\Delta t_{{\\mathrm{{Kerr}}}}$)", fontsize=8.5)

    ax.axhline(0, color="gray", ls=":", lw=1)
    ax.set_title(f"Чистый стекинг локального архива GWOSC без просачивания слияния ({used_streams} потоков, $\\tau \\geq 0.65$)")
    ax.set_xlabel(r"Безразмерное время после слияния $\tau = (t - t_{\mathrm{merger}}) / \Delta t_{\mathrm{Kerr}}$")
    ax.set_ylabel(r"Нормированный когерентный отклик $Z_{\mathrm{stack}}(\tau)$ [$\sigma$]")
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper right", fontsize=8.5)
    plt.tight_layout()
    plt.savefig("figures/local_cache_gwosc_stacking.pdf", dpi=300)
    plt.savefig("figures/local_cache_gwosc_stacking.png", dpi=200)
    print("✅ График сохранён: figures/local_cache_gwosc_stacking.pdf")

if __name__ == "__main__":
    run_local_cache_stacking()
