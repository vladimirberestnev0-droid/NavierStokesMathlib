import numpy as np
import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp

def throat_radius(eta, l_P=1.0, a_min_ratio=0.55):
    return np.sqrt((a_min_ratio * l_P)**2 + eta**2)

def conformal_factor_sq(a, l_P=1.0, alpha_1loop=1.0):
    x = a / l_P
    arg = 2.0 * (x**2) / (1.0 + x**2)
    return 1.0 + alpha_1loop * (1.0 / x**2) * np.log(arg)

def effective_scale_factor(eta, l_P=1.0, a_min_ratio=0.55, alpha_1loop=1.0):
    a = throat_radius(eta, l_P=l_P, a_min_ratio=a_min_ratio)
    phi2 = conformal_factor_sq(a, l_P=l_P, alpha_1loop=alpha_1loop)
    eps = 0.08
    phi_eff = np.power(phi2**2 + eps**2, 0.25)
    return phi_eff * a

def mukhanov_sasaki_potential(eta, l_P=1.0, a_min_ratio=0.55, alpha_1loop=1.0):
    h = 1e-4 * l_P
    am2 = effective_scale_factor(eta - 2*h, l_P, a_min_ratio, alpha_1loop)
    am1 = effective_scale_factor(eta - h,   l_P, a_min_ratio, alpha_1loop)
    a0  = effective_scale_factor(eta,       l_P, a_min_ratio, alpha_1loop)
    ap1 = effective_scale_factor(eta + h,   l_P, a_min_ratio, alpha_1loop)
    ap2 = effective_scale_factor(eta + 2*h, l_P, a_min_ratio, alpha_1loop)
    d2a = (-am2 + 16.0*am1 - 30.0*a0 + 16.0*ap1 - ap2) / (12.0 * h**2)
    return d2a / a0

def compute_scattering_reflection_fast(k_vals, eta_max=15.0, a_min_ratio=0.55, alpha_1loop=1.0):
    N = len(k_vals)
    # Решаем сразу для всех N волновых чисел одним вектором состояния (4*N)
    y0 = np.concatenate([
        np.cos(k_vals * eta_max),
        np.sin(k_vals * eta_max),
        -k_vals * np.sin(k_vals * eta_max),
        k_vals * np.cos(k_vals * eta_max)
    ])

    k_sq = k_vals**2

    def rhs(eta, y):
        V = mukhanov_sasaki_potential(eta, a_min_ratio=a_min_ratio, alpha_1loop=alpha_1loop)
        w2 = k_sq - V
        h_re, h_im, dh_re, dh_im = y[:N], y[N:2*N], y[2*N:3*N], y[3*N:]
        return np.concatenate([dh_re, dh_im, -w2 * h_re, -w2 * h_im])

    sol = solve_ivp(rhs, [eta_max, -eta_max], y0, method='DOP853', rtol=1e-9, atol=1e-11)
    y_end = sol.y[:, -1]
    h_minus = y_end[:N] + 1j * y_end[N:2*N]
    dh_minus = y_end[2*N:3*N] + 1j * y_end[3*N:]

    A_in = 0.5 * (h_minus + dh_minus / (1j * k_vals)) / np.exp(-1j * k_vals * eta_max)
    A_ref = 0.5 * (h_minus - dh_minus / (1j * k_vals)) / np.exp(1j * k_vals * eta_max)

    R_sq = np.abs(A_ref / A_in)**2
    T_sq = 1.0 / np.abs(A_in)**2
    phase_shift = np.angle(1.0 / A_in)

    return R_sq, T_sq, phase_shift

if __name__ == "__main__":
    print("Расчёт потенциала V_eff = a_tilde''/a_tilde...")
    eta_grid = np.linspace(-5.0, 5.0, 1200)
    V_conf = mukhanov_sasaki_potential(eta_grid, a_min_ratio=0.55, alpha_1loop=1.0)
    V_class = mukhanov_sasaki_potential(eta_grid, a_min_ratio=0.55, alpha_1loop=0.0)

    print("Векторное интегрирование рассеяния (320 мод одновременно)...")
    k_grid = np.linspace(0.20, 4.0, 320)
    R_conf, T_conf, phi_conf = compute_scattering_reflection_fast(k_grid, a_min_ratio=0.55, alpha_1loop=1.0)
    R_class, T_class, _ = compute_scattering_reflection_fast(k_grid, a_min_ratio=0.55, alpha_1loop=0.0)

    power_ratio = 1.0 + R_conf + 2.0 * np.sqrt(R_conf) * np.cos(2.0 * k_grid * 1.2 + phi_conf)
    unitarity_err = np.max(np.abs((R_conf + T_conf) - 1.0))

    print(f"Ошибка унитарности |R|^2 + |T|^2 - 1: {unitarity_err:.2e}")
    print(f"Пик отражения V_eff = a_tilde''/a_tilde: |R|^2 = {np.max(R_conf):.4f} при k = {k_grid[np.argmax(R_conf)]:.2f} / l_P")

    plt.style.use('seaborn-v0_8-whitegrid')
    fig, axes = plt.subplots(1, 3, figsize=(16, 4.8), dpi=200)

    axes[0].plot(eta_grid, V_conf, color='#1f77b4', lw=2.3, label='Конформный $V_{eff} = \\tilde{a}\'\'/\\tilde{a}$ ($\\alpha=1$)')
    axes[0].plot(eta_grid, V_class, color='#ff7f0e', lw=1.8, ls='--', label='Классический отскок $a\'\'/a$ ($\\alpha=0$)')
    axes[0].axhline(0, color='black', lw=0.8, alpha=0.5)
    axes[0].set_title('1. Потенциал $V_{eff}(\\eta) = \\tilde{a}\'\'/\\tilde{a}$', fontsize=11, fontweight='bold')
    axes[0].set_xlabel('Конформное время $\\eta / \\ell_P$')
    axes[0].set_ylabel('$V_{eff}(\\eta) \\cdot \\ell_P^2$')
    axes[0].legend(fontsize=8.5, loc='upper right')

    axes[1].plot(k_grid, R_conf, color='#d62728', lw=2.3, label='Конформная метрика $\\tilde{a} = \\varphi(a) a$')
    axes[1].plot(k_grid, R_class, color='#2ca02c', lw=1.8, ls='--', label='Классическая метрика ($\\varphi \\equiv 1$)')
    axes[1].set_title('2. Коэффициент отражения $|R(k)|^2$', fontsize=11, fontweight='bold')
    axes[1].set_xlabel('Волновое число $k \\cdot \\ell_P$')
    axes[1].set_ylabel('$|R(k)|^2$')
    axes[1].legend(fontsize=8.5)

    axes[2].plot(k_grid, power_ratio, color='#9467bd', lw=2.2, label='Спектр ПГВ с эхом $\\tilde{a}(\\eta)$')
    axes[2].axhline(1.0, color='black', lw=1.2, ls=':', label='Масштабно-инвариантный спектр')
    axes[2].axhline(4.0, color='#d62728', lw=1.0, ls='-.', alpha=0.6, label='Предел Lean 4 ($\\leq 4$)')
    axes[2].set_title('3. Модуляция спектра мощности ПГВ', fontsize=11, fontweight='bold')
    axes[2].set_xlabel('Волновое число $k \\cdot \\ell_P$')
    axes[2].set_ylabel('$\\mathcal{P}_T(k) / \\mathcal{P}_T^{class}(k)$')
    axes[2].legend(fontsize=8.5)

    plt.tight_layout()
    plt.savefig("figures/gw_planck_echo_spectrum.png", bbox_inches='tight')
    print("График сохранён: figures/gw_planck_echo_spectrum.png")
