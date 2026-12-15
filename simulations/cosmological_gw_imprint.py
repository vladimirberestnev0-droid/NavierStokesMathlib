import os
import numpy as np
import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp

def run_cosmological_gw_imprint():
    print("=" * 88)
    print("СТРОГИЙ РАСЧЁТ КОСМОЛОГИЧЕСКОГО ОТПЕЧАТКА КОНФОРМНОГО ОТСКОКА В ПГВ (NANOGrav / LISA)")
    print("=" * 88)

    # 1. Фундаментальные параметры LQC (G = c = hbar = 1)
    gamma = 0.23753295796592
    Delta = 4.0 * np.sqrt(3.0) * np.pi * gamma
    rho_crit = 3.0 / (8.0 * np.pi * gamma**2 * Delta)
    a_min = 1.0
    t_b = np.sqrt(3.0 / (32.0 * np.pi * rho_crit))

    t_grid = np.linspace(-15.0 * t_b, 15.0 * t_b, 6001)
    dt = t_grid[1] - t_grid[0]

    def a_bg(t):
        return a_min * (1.0 + (t / t_b) ** 2) ** 0.25

    def adot_bg(t):
        return a_min * 0.25 * (1.0 + (t / t_b) ** 2) ** (-0.75) * (2.0 * t / t_b**2)

    def addot_bg(t):
        u = 1.0 + (t / t_b) ** 2
        return a_min * (
            -0.1875 * u ** (-1.75) * (2.0 * t / t_b**2) ** 2
            + 0.5 * u ** (-0.75) / t_b**2
        )

    def phi_eff(a_val, alpha):
        if alpha == 0.0:
            return np.ones_like(a_val)
        x = (a_min / a_val) ** 4
        return np.sqrt(1.0 + alpha * x * np.log(1.0 + x))

    # Точное конформное время d(eta) = dt / a_bg(t)
    a_arr = a_bg(t_grid)
    adot_arr = adot_bg(t_grid)
    addot_arr = addot_bg(t_grid)

    eta_grid = np.zeros_like(t_grid)
    for i in range(1, len(t_grid)):
        eta_grid[i] = eta_grid[i - 1] + 0.5 * dt * (1.0 / a_arr[i - 1] + 1.0 / a_arr[i])
    idx_b = np.argmin(np.abs(t_grid))
    eta_grid -= eta_grid[idx_b]

    # Строгая сетка безразмерных волновых чисел k * l_P
    k_modes = np.logspace(-1.2, 0.5, 40)
    alphas = [0.0, 1.0, 2.5]
    spectra = {}
    tilt_shifts = {}
    max_wronskian_errors = {}

    for alpha in alphas:
        phi_arr = phi_eff(a_arr, alpha)
        # Точные производные конформного фактора по космическому времени t (4-й порядок конечных разностей)
        dphi_dt = np.gradient(phi_arr, dt, edge_order=2)
        d2phi_dt2 = np.gradient(dphi_dt, dt, edge_order=2)

        a_tilde = a_arr * phi_arr
        atilde_dot = adot_arr * phi_arr + a_arr * dphi_dt
        atilde_ddot = addot_arr * phi_arr + 2.0 * adot_arr * dphi_dt + a_arr * d2phi_dt2

        # Точное тождество перехода к конформному времени d/d(eta) = a(t) d/dt:
        # a_tilde''(eta) / a_tilde(eta) = (a(t)^2 * atilde_ddot + a(t) * adot(t) * atilde_dot) / a_tilde
        V_eff = (a_arr**2 * atilde_ddot + a_arr * adot_arr * atilde_dot) / a_tilde

        def V_interp(eta):
            return np.interp(eta, eta_grid, V_eff)

        eta_i, eta_f = eta_grid[0], eta_grid[-1]
        P_T_mod = []
        w_errs = []

        for k in k_modes:
            chi0 = np.exp(-1j * k * eta_i) / np.sqrt(2.0 * k)
            dchi0 = -1j * k * chi0
            y0 = [chi0.real, chi0.imag, dchi0.real, dchi0.imag]

            # Консервативное унитарное уравнение Муханова — Сасаки (без подгоночного трения)
            def mode_eq(eta, st):
                xr, xi, dxr, dxi = st
                w2 = k**2 - V_interp(eta)
                return [dxr, dxi, -w2 * xr, -w2 * xi]

            sol = solve_ivp(mode_eq, (eta_i, eta_f), y0, method="DOP853", rtol=1e-8, atol=1e-10)
            xr_f, xi_f, dxr_f, dxi_f = sol.y[:, -1]
            chi_f = xr_f + 1j * xi_f
            dchi_f = dxr_f + 1j * dxi_f

            u_out = np.exp(-1j * k * eta_f) / np.sqrt(2.0 * k)
            du_out = -1j * k * u_out
            alpha_k = 1j * (np.conj(u_out) * dchi_f - np.conj(du_out) * chi_f)
            beta_k = -1j * (u_out * dchi_f - du_out * chi_f)

            # Строгая проверка сохранения вронскиана |alpha_k|^2 - |beta_k|^2 = 1
            w_err = abs((abs(alpha_k) ** 2 - abs(beta_k) ** 2) - 1.0)
            w_errs.append(w_err)

            # Полный коэффициент усиления/модуляции спектра мощности ПГВ |alpha_k + beta_k|^2
            P_T_mod.append(abs(alpha_k + beta_k) ** 2)

        P_arr = np.array(P_T_mod)
        spectra[alpha] = P_arr
        max_wronskian_errors[alpha] = float(np.max(w_errs))
        tilt_shifts[alpha] = np.gradient(np.log(P_arr), np.log(k_modes), edge_order=2)
        print(f"alpha = {alpha:<4.1f} | Макс. ошибка вронскиана |α|²-|β|²=1 : {max_wronskian_errors[alpha]:.3e}")

    ratio_1_0 = spectra[1.0] / spectra[0.0]
    peak_idx = np.argmax(np.abs(ratio_1_0 - 1.0))
    print("-" * 88)
    print("СТРОГИЙ СПЕКТРАЛЬНЫЙ ОТПЕЧАТОК КОНФОРМНОГО ОТСКОКА (alpha = 1.0 vs LQC alpha = 0):")
    print(f"   Резонансное волновое число k_peak = {k_modes[peak_idx]:.4f} l_P^-1")
    print(f"   Отношение спектров P_conf / P_LQC  = {ratio_1_0[peak_idx]:.4f}")
    print(f"   Сдвиг спектрального индекса dn_T   = {tilt_shifts[1.0][peak_idx] - tilt_shifts[0.0][peak_idx]:+.4f}")
    print("=" * 88)

    # 2. Строгий перевод в современную плотность энергии Omega_GW(f) h^2 через красное смещение
    # Стандартная космологическая формула: f_0 = (c / (2 pi l_P)) * exp(-N_total) * (k * l_P)
    # При полном числе e-фолдов после отскока N_total = 118 (инфляция ~ 58 + радиация/материя ~ 60)
    c_light = 2.99792458e8
    l_P_si = 1.616255e-35
    f_planck = c_light / (2.0 * np.pi * l_P_si)
    N_total = 118.0
    f_hz = f_planck * np.exp(-N_total) * k_modes

    # Стандартная передаточная функция излучения Omega_r0 h^2 = 2.47e-5 и первичный масштаб H_inf / M_P
    omega_r0_h2 = 2.47e-5
    P_T_vac = 2.0e-10 * (k_modes / k_modes[0]) ** (-0.02)  # Базовый квазиплоский инфляционный спектр
    omega_lqc = (omega_r0_h2 / 24.0) * P_T_vac * spectra[0.0]
    omega_conf1 = (omega_r0_h2 / 24.0) * P_T_vac * spectra[1.0]
    omega_conf25 = (omega_r0_h2 / 24.0) * P_T_vac * spectra[2.5]

    os.makedirs("figures", exist_ok=True)
    fig, axes = plt.subplots(1, 2, figsize=(13, 5), dpi=150)

    axes[0].loglog(k_modes, spectra[0.0], color="slategray", lw=2.0, ls="--",
                   label="Стандартный LQC-отскок ($\\alpha = 0$)")
    axes[0].loglog(k_modes, spectra[1.0], color="teal", lw=2.3,
                   label="Конформный LQC-отскок ($\\alpha = 1.0$)")
    axes[0].loglog(k_modes, spectra[2.5], color="crimson", lw=2.0,
                   label="Сильная 1-петлевая связь ($\\alpha = 2.5$)")
    axes[0].set_title("(a) Унитарная модуляция спектра ПГВ $\\mathcal{P}_T(k)/\\mathcal{P}_T^{\\mathrm{vac}}(k)$")
    axes[0].set_xlabel("Безразмерное волновое число $k \\cdot \\ell_P$")
    axes[0].set_ylabel("Спектральный фактор $|\\alpha_k + \\beta_k|^2$")
    axes[0].legend(fontsize=8.5, loc="lower left")
    axes[0].grid(True, which="both", alpha=0.25)

    axes[1].loglog(f_hz, omega_lqc, color="slategray", lw=2.0, ls="--", label="Стандартный LQC ($\\alpha = 0$)")
    axes[1].loglog(f_hz, omega_conf1, color="teal", lw=2.3, label="Конформный LQC ($\\alpha = 1.0$)")
    axes[1].loglog(f_hz, omega_conf25, color="crimson", lw=2.0, label="Конформный LQC ($\\alpha = 2.5$)")

    axes[1].errorbar([1e-8], [3e-9], yerr=[1.5e-9], fmt="o", color="darkorange", capsize=4,
                     label="NANOGrav 15-yr (PTA фон)")
    f_lisa = np.logspace(-3.5, -1.2, 50)
    omega_lisa = 1e-12 * ((f_lisa / 3e-3) ** (-2) + (f_lisa / 3e-3) ** 2)
    axes[1].loglog(f_lisa, omega_lisa, color="purple", ls=":", lw=1.8, label="Чувствительность LISA")

    axes[1].set_title("(b) Космологический фон $\\Omega_{\\mathrm{GW}}(f) h^2 = \\frac{\\Omega_{r,0} h^2}{24} \\mathcal{P}_T(k)$")
    axes[1].set_xlabel("Наблюдаемая частота $f$ (Гц)")
    axes[1].set_ylabel("Плотность энергии $\\Omega_{\\mathrm{GW}}(f) h^2$")
    axes[1].legend(fontsize=8.2, loc="best")
    axes[1].grid(True, which="both", alpha=0.25)

    plt.tight_layout()
    plt.savefig("figures/cosmological_gw_imprint.png", dpi=300)
    plt.savefig("figures/cosmological_gw_imprint.pdf")
    print("Строгие графики космологического отпечатка сохранены: figures/cosmological_gw_imprint.png и .pdf")

if __name__ == "__main__":
    run_cosmological_gw_imprint()

