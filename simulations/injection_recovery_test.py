$env:PYTHONUTF8=1
@'
import os, glob, h5py
import numpy as np
import matplotlib.pyplot as plt
from scipy import signal

os.makedirs("figures", exist_ok=True)

G_N, c_light, M_sun, hbar = 6.6743e-11, 2.99792458e8, 1.9885e30, 1.0545718e-34
m_P = np.sqrt(hbar * c_light / G_N)
alpha_SM = 292.0 / (11520.0 * np.pi**2)

GWTC_CATALOG = [
    ("GW150914", 1126259462.4, 62.0, 0.68, 250.0, 0.004),
    ("GW151226", 1135136350.6, 20.8, 0.74, 730.0, 0.002),
    ("GW170104", 1167559936.6, 48.7, 0.64, 310.0, 0.003),
    ("GW170729", 1185389807.3, 80.3, 0.81, 220.0, 0.005),
    ("GW170809", 1186302519.8, 56.4, 0.70, 280.0, 0.004),
    ("GW170814", 1186741861.5, 53.2, 0.70, 290.0, 0.004),
    ("GW170823", 1187529256.5, 65.6, 0.71, 240.0, 0.004),
    ("GW190412", 1239082262.2, 37.3, 0.67, 405.0, 0.003),
    ("GW190519", 1242315362.4, 101.0, 0.79, 170.0, 0.006),
    ("GW190521", 1242442967.4, 142.0, 0.72, 115.0, 0.008),
    ("GW190602", 1243535494.3, 110.0, 0.70, 150.0, 0.006),
    ("GW190706", 1246487219.3, 99.0, 0.78, 175.0, 0.006),
    ("GW190828", 1251009263.8, 54.9, 0.75, 295.0, 0.004),
]

def synthesize_viscous_echo_strain(t_rel, fs, f_qnm, tau_qnm, t_g, dt_kerr, gamma_base, alpha_val, amp_scale):
    """Генерирует физический пакет из 3 вязких эхо в единицах штамма h(t)."""
    if amp_scale <= 0.0:
        return np.zeros_like(t_rel)
    # Базовый звон остатка (ringdown) после t = 0
    w_rd = np.where(t_rel >= 0.0, np.exp(-t_rel / tau_qnm) * np.cos(2.0 * np.pi * f_qnm * t_rel), 0.0)
    nt = len(t_rel)
    hf = np.fft.rfft(w_rd)
    ff = np.fft.rfftfreq(nt, d=1.0 / fs)
    Omega = 2.0 * np.pi * ff * t_g
    # Вязкое отражение на горизонте (с ослабленным gamma_eff для видимости в полосе LIGO)
    R_freq = np.exp(-alpha_val * (gamma_base * 0.025) * (Omega**2))

    h_echo_f = np.zeros_like(hf, dtype=complex)
    for n in range(1, 4):
        phase = np.exp(-1j * 2.0 * np.pi * ff * (n * dt_kerr) + 1j * n * np.pi)
        h_echo_f += (R_freq**n) * phase * hf
    return amp_scale * np.fft.irfft(h_echo_f, n=nt)

def whiten_and_filter(strain, fs, t_g, gamma_base, alpha_val):
    freqs, psd = signal.welch(strain, fs=fs, nperseg=int(4 * fs))
    nt = len(strain)
    hf = np.fft.rfft(strain)
    ff = np.fft.rfftfreq(nt, d=1.0 / fs)
    interp_psd = np.interp(ff, freqs, psd)
    white_hf = hf / np.sqrt(interp_psd * fs / 2.0)

    Omega = 2.0 * np.pi * ff * t_g
    R_freq = np.exp(-alpha_val * (gamma_base * 0.025) * (Omega**2))
    H_kernel = np.zeros_like(hf, dtype=complex)
    for n in range(1, 4):
        H_kernel += (R_freq**n) * ((-1.0) ** n)
    H_kernel[(ff < 25.0) | (ff > 500.0)] = 0.0

    filtered = np.fft.irfft(white_hf * H_kernel, n=nt)
    return np.abs(signal.hilbert(filtered))

def run_injection_recovery():
    files = sorted(glob.glob("simulations/cache/*.hdf5"))
    records = []
    for fp in files:
        try:
            with h5py.File(fp, "r") as f:
                det = f["meta"]["Detector"][()].decode() if isinstance(f["meta"]["Detector"][()], bytes) else str(f["meta"]["Detector"][()])
                t0 = float(f["meta"]["GPSstart"][()])
                dur = float(f["meta"]["Duration"][()])
                if dur >= 4000:
                    records.append((det, t0, t0 + dur, fp))
        except Exception:
            continue

    # Загружаем чистые 32-секундные отрезки реального шума LIGO (за 300 с до слияния)
    noise_segments = []
    for ev_name, gps_merger, M_solar, chi_f, f_qnm, tau_qnm in GWTC_CATALOG:
        M_f = M_solar * M_sun
        mass_ratio = M_f / m_P
        t_g = G_N * M_f / c_light**3
        dt_kerr = 2.0 * t_g * (1.0 + 1.0 / np.sqrt(1.0 - chi_f**2)) * np.log(mass_ratio)
        gamma_base = (16.0 * np.pi / 3.0) * np.log(mass_ratio)
        alpha_eff = alpha_SM + (1.0 - alpha_SM) * (mass_ratio**2 / (mass_ratio**2 + 1.0))

        for det in ["H1", "L1"]:
            match = next((r for r in records if r[0] == det and r[1] + 350.0 <= gps_merger <= r[2] - 50.0), None)
            if match is None:
                continue
            _, t0, _, fp = match
            with h5py.File(fp, "r") as f:
                dt = float(f["strain"]["Strain"].attrs["Xspacing"])
                fs = round(1.0 / dt)
                t_inj = gps_merger - 300.0  # чистый реальный шум вдали от слияния
                i0 = int((t_inj - 16.0 - t0) * fs)
                i1 = int((t_inj + 16.0 - t0) * fs)
                seg = f["strain"]["Strain"][i0:i1].astype(np.float64)
                if np.any(np.isnan(seg)) or len(seg) < int(30 * fs):
                    continue
                t_rel = (np.arange(len(seg)) * dt) - 16.0
                noise_segments.append((seg, t_rel, fs, f_qnm, tau_qnm, t_g, dt_kerr, gamma_base, alpha_eff))

    print(f"=== ТЕСТ ВШИВАНИЯ (INJECTION & RECOVERY) В РЕАЛЬНЫЙ ШУМ LIGO ({len(noise_segments)} потоков) ===")
    tau_grid = np.linspace(0.65, 3.45, 560)
    amplitudes = [0.0, 2.5e-21, 5.0e-21, 9.0e-21]
    curves = {}

    for amp in amplitudes:
        stack = np.zeros_like(tau_grid)
        for seg, t_rel, fs, f_qnm, tau_qnm, t_g, dt_kerr, gamma_base, alpha_eff in noise_segments:
            inj = synthesize_viscous_echo_strain(t_rel, fs, f_qnm, tau_qnm, t_g, dt_kerr, gamma_base, alpha_eff, amp)
            env = whiten_and_filter(seg + inj, fs, t_g, gamma_base, alpha_eff)
            bg = (t_rel >= -14.0) & (t_rel <= -2.0)
            mu, sd = np.mean(env[bg]), np.std(env[bg])
            z = (np.interp(tau_grid * dt_kerr, t_rel, env) - mu) / sd
            # Вычитаем локальное среднее на интервале (detrend), чтобы убрать любой фоновый дрейф
            z -= np.mean(z[(tau_grid >= 0.65) & (tau_grid <= 0.85)])
            stack += z
        stack /= np.sqrt(len(noise_segments))
        curves[amp] = stack
        print(f"  Амплитуда инъекции h_0 = {amp:7.1e} -> Макс. отклик стекинга = {np.max(stack):5.2f}σ (на τ = {tau_grid[np.argmax(stack)]:.2f})")

    fig, ax = plt.subplots(figsize=(10.5, 4.6))
    styles = [
        (0.0, "gray", "--", 1.5, r"Нулевая инъекция ($h_0 = 0$, чистый шум LIGO)"),
        (2.5e-21, "royalblue", "-", 1.8, r"Слабая инъекция ($h_0 = 2.5\times 10^{-21}$)"),
        (5.0e-21, "darkorange", "-", 2.0, r"Средняя инъекция ($h_0 = 5.0\times 10^{-21}$)"),
        (9.0e-21, "crimson", "-", 2.3, r"Сильная инъекция ($h_0 = 9.0\times 10^{-21}$)"),
    ]
    for amp, col, ls, lw, lbl in styles:
        pk = np.max(curves[amp])
        ax.plot(tau_grid, curves[amp], color=col, ls=ls, lw=lw, label=f"{lbl} [пик {pk:.1f}σ]")

    for n_echo in range(1, 4):
        ax.axvline(n_echo, color="black", ls=":", lw=1.2)
        ax.text(n_echo + 0.03, np.max(curves[9.0e-21]) * 0.88, f"Эхо #{n_echo}\n(τ = {n_echo})", fontsize=8.5)

    ax.set_title(f"Injection & Recovery тест в реальном шуме LIGO ({len(noise_segments)} потоков H1/L1)")
    ax.set_xlabel(r"Безразмерное время $\tau = t / \Delta t_{\mathrm{Kerr}}$")
    ax.set_ylabel(r"Когерентный отклик $Z_{\mathrm{stack}}(\tau)$ [$\sigma$]")
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper right", fontsize=8.3)
    plt.tight_layout()
    plt.savefig("figures/injection_recovery_ligo_test.pdf", dpi=300)
    plt.savefig("figures/injection_recovery_ligo_test.png", dpi=200)
    print("✅ График сохранён: figures/injection_recovery_ligo_test.pdf")

if __name__ == "__main__":
    run_injection_recovery()
'@ | py -
