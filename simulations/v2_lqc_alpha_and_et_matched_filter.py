import numpy as np
import matplotlib.pyplot as plt
from pathlib import Path

Path("simulations").mkdir(exist_ok=True)
Path("figures").mkdir(exist_ok=True)

# 1. Кроссовер alpha_eff(M_f) от планковской массы до LIGO
alpha_SM = 292.0 / (11520.0 * np.pi**2)  # ~ 2.568e-3
mass_ratios = np.logspace(-2, 40, 500)   # M_f / m_P от 0.01 до 10^40
alpha_eff = alpha_SM + (1.0 - alpha_SM) * (mass_ratios**2 / (mass_ratios**2 + 1.0))

# 2. Байесовское восстановление alpha в шуме Einstein Telescope (ET-D)
rng = np.random.default_rng(42)
fs = 2048.0
T_dur = 4.0
t = np.arange(0, T_dur, 1.0 / fs)
N_samp = len(t)
freqs = np.fft.rfftfreq(N_samp, d=1.0 / fs)
freqs_safe = np.maximum(freqs, 5.0)

# Аналитическая аппроксимация PSD шума Einstein Telescope (ET-D)
psd_et = 1e-50 * ((freqs_safe / 100.0)**(-4.1) + 0.15 * (freqs_safe / 100.0)**2 + 1.0)

# Параметры остатка GW150914: M_f = 62 M_sun, chi_f = 0.68
G_N, c_light, M_sun, hbar = 6.6743e-11, 2.9979e8, 1.9885e30, 1.05457e-34
M_f = 62.0 * M_sun
m_P = np.sqrt(hbar * c_light / G_N)
t_g = G_N * M_f / c_light**3
chi_f = 0.68
dt_kerr = 2.0 * t_g * (1.0 + 1.0 / np.sqrt(1.0 - chi_f**2)) * np.log(M_f / m_P)
gamma_base = (16.0 * np.pi / 3.0) * np.log(M_f / m_P)

f_qnm, tau_qnm = 250.0, 0.004
mask = (freqs >= 15.0) & (freqs <= 512.0)

def inner_product(a_f, b_f):
    return 4.0 * np.real(np.sum(a_f[mask] * np.conj(b_f[mask]) / (psd_et[mask] * fs * N_samp)))

def echo_template(t_arr, alpha_val, amp_val, N_echoes=3):
    dt_p = t_arr - 0.3
    w = np.where(dt_p >= 0, np.exp(-dt_p / tau_qnm) * np.cos(2 * np.pi * f_qnm * dt_p), 0.0)
    h_rd_f = np.fft.rfft(amp_val * w)
    Omega = 2.0 * np.pi * freqs * t_g
    R_freq = np.exp(-alpha_val * gamma_base * Omega**2)
    h_echo_f = np.zeros_like(h_rd_f, dtype=complex)
    for n in range(1, N_echoes + 1):
        phase_shift = np.exp(-1j * 2.0 * np.pi * freqs * (n * dt_kerr) + 1j * n * np.pi)
        h_echo_f += (R_freq**n) * phase_shift * h_rd_f
    return np.fft.irfft(h_echo_f, n=len(t_arr))

# Автоматическая калибровка амплитуды под SNR_echo(ET) = 10.17σ из Раздела 6
h_unit_f = np.fft.rfft(echo_template(t, 1.00, 1.0, N_echoes=3))
snr_unit = np.sqrt(inner_product(h_unit_f, h_unit_f))
h_amp = 10.17 / snr_unit

# Точная дискретная нормировка шума rfft по теореме Парсеваля: E[|n[k]|^2] = 0.5 * PSD * fs * N
sigma_fft = np.sqrt(0.25 * psd_et * fs * N_samp)
noise_f = (rng.normal(0, 1, len(freqs)) + 1j * rng.normal(0, 1, len(freqs))) * sigma_fft

alpha_true = 1.00
h_true = echo_template(t, alpha_true, h_amp, N_echoes=3)
h_true_f = np.fft.rfft(h_true)
data_f = h_true_f + noise_f

snr_optimal = np.sqrt(inner_product(h_true_f, h_true_f))

# Точное логарифмическое правдоподобие Delta ln L(alpha) = -0.5 * <d - h(alpha) | d - h(alpha)>
alphas_grid = np.linspace(0.5, 1.6, 221)
logL_curve = []

for a_try in alphas_grid:
    tmpl_f = np.fft.rfft(echo_template(t, a_try, h_amp, N_echoes=3))
    res_f = data_f - tmpl_f
    logL_curve.append(-0.5 * inner_product(res_f, res_f))

logL_curve = np.array(logL_curve)
logL_rel = logL_curve - np.max(logL_curve)
best_idx = np.argmax(logL_rel)
alpha_rec = alphas_grid[best_idx]

# 1-сигма доверительный интервал (Delta ln L >= -0.5)
within_1sig = alphas_grid[logL_rel >= -0.5]
alpha_err = 0.5 * (within_1sig.max() - within_1sig.min())

print(f"alpha_SM = {alpha_SM:.5f}, alpha_eff(62 M_sun) = {alpha_eff[-1]:.6f}")
print(f"Задержка эха Керра dt_Kerr = {dt_kerr*1000:.1f} мс")
print(f"Оптимальный SNR эха в ET-D = {snr_optimal:.2f}σ")
print(f"Восстановлено по лог-правдоподобию в ET-D: alpha = {alpha_rec:.2f} ± {alpha_err:.2f}")

fig, axes = plt.subplots(1, 2, figsize=(12.5, 4.5))

# Панель 1: Непертурбативный кроссовер alpha_eff(M_f)
axes[0].semilogx(mass_ratios, alpha_eff, color='navy', lw=2.5)
axes[0].axhline(alpha_SM, color='gray', ls='--', label=rf'Пертурбативная СМ ($\alpha_{{SM}} = {alpha_SM:.4f}$)')
axes[0].axhline(1.0, color='crimson', ls=':', lw=1.8, label=r'Предел насыщения КСС / LQC ($\alpha \to 1$)')
axes[0].scatter([5.67e39], [1.0], color='crimson', zorder=5, s=60)
axes[0].annotate(r'GW150914 ($62\,M_\odot$)' + '\n' + r'$\alpha_{\mathrm{eff}} = 1.000$',
                 xy=(5.67e39, 1.0), xytext=(1e25, 0.72),
                 arrowprops=dict(arrowstyle='->', color='crimson'), fontsize=9, color='crimson')
axes[0].set_title(r'1. Непертурбативное насыщение $\alpha_{\mathrm{eff}}(M_f)$ в LQG')
axes[0].set_xlabel(r'Отношение масс чёрной дыры $M_f / m_P$')
axes[0].set_ylabel(r'Эффективный коэффициент $\alpha_{\mathrm{eff}}$')
axes[0].set_ylim(-0.05, 1.12)
axes[0].grid(True, which='both', alpha=0.3)
axes[0].legend(loc='center left', fontsize=8.5)

# Панель 2: Профиль лог-правдоподобия Delta ln L(alpha) в шуме Einstein Telescope
axes[1].plot(alphas_grid, logL_rel, color='teal', lw=2.4, label=r'Профиль правдоподобия $\Delta\ln\mathcal{L}(\alpha)$')
axes[1].axhline(-0.5, color='gray', ls=':', lw=1.2, label=r'Порог $1\sigma$ ($\Delta\ln\mathcal{L} = -0.5$)')
axes[1].axvline(alpha_true, color='k', ls='--', lw=1.5, label=rf'Истинное $\alpha = {alpha_true:.2f}$')
axes[1].axvspan(alpha_rec - alpha_err, alpha_rec + alpha_err, color='teal', alpha=0.2,
                label=rf'Оценка ET-D: $\alpha = {alpha_rec:.2f} \pm {alpha_err:.2f}$ ($\mathrm{{SNR}}={snr_optimal:.1f}\sigma$)')
axes[1].set_title(r'2. Восстановление $\alpha$ в шуме Einstein Telescope (ET-D)')
axes[1].set_xlabel(r'Параметр вязкой диссипации $\alpha$')
axes[1].set_ylabel(r'$\Delta\ln\mathcal{L}(\alpha)$')
axes[1].set_ylim(-6.0, 0.5)
axes[1].grid(True, alpha=0.3)
axes[1].legend(loc='lower left', fontsize=8.5)

plt.tight_layout()
plt.savefig("figures/v2_lqc_alpha_and_et_template.pdf", dpi=300)
plt.savefig("figures/v2_lqc_alpha_and_et_template.png", dpi=200)
print("✅ Обновлённый график сохранён: figures/v2_lqc_alpha_and_et_template.pdf")
