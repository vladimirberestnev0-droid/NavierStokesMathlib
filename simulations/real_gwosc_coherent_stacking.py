import ssl
ssl._create_default_https_context = ssl._create_unverified_context
import numpy as np
import matplotlib.pyplot as plt
from scipy import signal
from gwosc import datasets
from gwosc.locate import get_event_urls
import urllib.request
import h5py
import os

os.makedirs("figures", exist_ok=True)
os.makedirs("data_cache", exist_ok=True)

G_N, c_light, M_sun, hbar = 6.6743e-11, 2.99792458e8, 1.9885e30, 1.0545718e-34
m_P = np.sqrt(hbar * c_light / G_N)

# Реальные события GWTC с известными параметрами остатка (M_f [M_sun], chi_f, f_qnm [Hz])
EVENTS = [
    ("GW150914-v3", 62.0, 0.68, 250.0),
    ("GW170104-v2", 48.7, 0.64, 310.0),
    ("GW170814-v3", 53.2, 0.70, 290.0),
    ("GW190521-v3", 142.0, 0.72, 115.0),
    ("GW190412-v3", 37.3, 0.67, 405.0),
    ("GW190814-v3", 25.6, 0.28, 520.0),
]

def fetch_strain(event_name, detector="H1"):
    cache_file = f"data_cache/{event_name}_{detector}.hdf5"
    gps = datasets.event_gps(event_name)
    if not os.path.exists(cache_file):
        urls = get_event_urls(event_name, detector=detector, duration=32, sample_rate=4096)
        if not urls:
            return None, None, gps
        urllib.request.urlretrieve(urls[0], cache_file)
    with h5py.File(cache_file, "r") as f:
        strain = f["strain"]["Strain"][:]
        dt = f["strain"]["Strain"].attrs["Xspacing"]
        t0 = f["meta"]["GPSstart"][()]
    t = t0 + np.arange(len(strain)) * dt
    return t, strain, gps

def whiten(strain, fs):
    freqs, psd = signal.welch(strain, fs=fs, nperseg=int(4 * fs))
    nt = len(strain)
    hf = np.fft.rfft(strain)
    ff = np.fft.rfftfreq(nt, d=1.0 / fs)
    interp_psd = np.interp(ff, freqs, psd)
    white_hf = hf / np.sqrt(interp_psd * fs / 2.0)
    return np.fft.irfft(white_hf, n=nt)

def run_gwosc_stacking():
    print("=== КОГЕРЕНТНЫЙ СТЕКИНГ РЕАЛЬНЫХ ДАННЫХ GWOSC (LIGO H1 + L1) ===")
    tau_grid = np.linspace(0.2, 3.5, 660)  # нормированное время (t - t_merger) / dt_Kerr
    stacked_viscous = np.zeros_like(tau_grid)
    stacked_mirror = np.zeros_like(tau_grid)
    offsource_peaks = []
    valid_count = 0

    for ev_name, M_solar, chi_f, f_qnm in EVENTS:
        M_f = M_solar * M_sun
        t_g = G_N * M_f / c_light**3
        dt_kerr = 2.0 * t_g * (1.0 + 1.0 / np.sqrt(1.0 - chi_f**2)) * np.log(M_f / m_P)
        gamma_base = (16.0 * np.pi / 3.0) * np.log(M_f / m_P)

        for det in ["H1", "L1"]:
            try:
                t, strain, gps = fetch_strain(ev_name, det)
            except Exception as e:
                print(f"  [!] Пропуск {ev_name} {det}: {e}")
                continue
            if t is None:
                continue

            fs = round(1.0 / (t[1] - t[0]))
            w_strain = whiten(strain, fs)

            # 1) Вязкий низкочастотный фильтр нашей модели (alpha_eff = 1, f < 0.8 * f_qnm)
            f_cut_visc = max(25.0, min(0.8 * f_qnm, 180.0))
            sos_visc = signal.butter(4, [20.0, f_cut_visc], btype="bandpass", fs=fs, output="sos")
            env_visc = np.abs(signal.hilbert(signal.sosfiltfilt(sos_visc, w_strain)))

            # 2) Невзякий широкополосный фильтр идеального зеркала (alpha = 0, около f_qnm)
            f_hi = min(1.4 * f_qnm, 0.45 * fs)
            sos_mir = signal.butter(4, [0.5 * f_qnm, f_hi], btype="bandpass", fs=fs, output="sos")
            env_mir = np.abs(signal.hilbert(signal.sosfiltfilt(sos_mir, w_strain)))

            # Нормировка по фоновому шуму до слияния (t_merger - 10s ... t_merger - 2s)
            bg_mask = (t >= gps - 10.0) & (t <= gps - 2.0)
            mu_v, sd_v = np.mean(env_visc[bg_mask]), np.std(env_visc[bg_mask])
            mu_m, sd_m = np.mean(env_mir[bg_mask]), np.std(env_mir[bg_mask])

            t_target = gps + tau_grid * dt_kerr
            z_visc = (np.interp(t_target, t, env_visc) - mu_v) / sd_v
            z_mir = (np.interp(t_target, t, env_mir) - mu_m) / sd_m

            stacked_viscous += z_visc
            stacked_mirror += z_mir
            valid_count += 1

            # Оценка фона по 40 случайным сдвигам вне слияния (off-source)
            for shift in np.linspace(-12.0, -3.0, 20):
                t_off = gps + shift + tau_grid * dt_kerr
                z_off = (np.interp(t_off, t, env_visc) - mu_v) / sd_v
                offsource_peaks.append(z_off)

            print(f"  [+] {ev_name} ({det}): dt_Kerr = {dt_kerr*1000:.1f} мс | max Z_visc = {np.max(z_visc):.2f}")

    if valid_count == 0:
        print("Не удалось загрузить данные GWOSC. Проверьте подключение к интернету.")
        return

    stacked_viscous /= np.sqrt(valid_count)
    stacked_mirror /= np.sqrt(valid_count)

    # Строим распределение случайных стекингов фона (Monte Carlo по off-source окнам)
    offsource_peaks = np.array(offsource_peaks)
    rng = np.random.default_rng(42)
    mc_max = []
    for _ in range(1000):
        idx = rng.choice(len(offsource_peaks), size=valid_count, replace=True)
        mc_stack = np.sum(offsource_peaks[idx], axis=0) / np.sqrt(valid_count)
        mc_max.append(np.max(mc_stack))
    mc_max = np.array(mc_max)

    peak_visc = float(np.max(stacked_viscous))
    p_val = float(np.mean(mc_max >= peak_visc))
    print(f"\nИТОГ СТЕКИНГА ({valid_count} потоков детекторов):")
    print(f"  Пик когерентного стекинга (наша модель, α=1): {peak_visc:.2f}σ (off-source p-value = {p_val:.3f})")
    print(f"  Пик когерентного стекинга (зеркало, α=0)    : {np.max(stacked_mirror):.2f}σ")

    fig, ax = plt.subplots(figsize=(10.5, 4.6))
    ax.plot(tau_grid, stacked_viscous, color="crimson", lw=2.2,
            label=rf"Конформно-вязкий фильтр ($\alpha_{{\mathrm{{eff}}}}=1$, низкие $f$): пик ${peak_visc:.2f}\sigma$ ($p={p_val:.3f}$)")
    ax.plot(tau_grid, stacked_mirror, color="royalblue", lw=1.5, alpha=0.8,
            label=rf"Невзякое зеркало ($\alpha=0$, полоса QNM): пик ${np.max(stacked_mirror):.2f}\sigma$")
    for n_echo in [1, 2, 3]:
        ax.axvline(n_echo, color="black", ls="--", lw=1.2, alpha=0.7)
        ax.text(n_echo + 0.04, ax.get_ylim()[1] * 0.85, f"Эхо #{n_echo}\n($t = {n_echo}\\Delta t_{{\\mathrm{{Kerr}}}}$)", fontsize=8.5)
    ax.axhline(0, color="gray", ls=":", lw=1)
    ax.set_title(f"Когерентный стекинг реальных данных GWOSC ({valid_count} потоков LIGO H1/L1)")
    ax.set_xlabel(r"Безразмерное время после слияния $\tau = (t - t_{\mathrm{merger}}) / \Delta t_{\mathrm{Kerr}}$")
    ax.set_ylabel(r"Нормированный когерентный отклик $Z_{\mathrm{stack}}(\tau)$ [$\sigma$]")
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper right", fontsize=8.5)
    plt.tight_layout()
    plt.savefig("figures/real_gwosc_coherent_stacking.pdf", dpi=300)
    plt.savefig("figures/real_gwosc_coherent_stacking.png", dpi=200)
    print("✅ График сохранён: figures/real_gwosc_coherent_stacking.pdf")

if __name__ == "__main__":
    run_gwosc_stacking()
