import os
import numpy as np
import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp


def run_lqc_bogoliubov_verification():
    # ========================================================================
    # 1. ПАРАМЕТРЫ LQC (В ПЛАНКОВСКИХ ЕДИНИЦАХ G = c = hbar = 1)
    # ========================================================================
    G = 1.0
    c = 1.0
    hbar = 1.0
    l_P = np.sqrt(hbar * G / c**3)
    kappa_E = 8.0 * np.pi * G / c**4

    # Стандартное значение параметра Барберо — Иммирци (из энтропии чёрных дыр)
    gamma = 0.23753295796592

    # Минимальный квант площади LQG: Delta = 4 * sqrt(3) * pi * gamma * l_P^2
    Delta = 4.0 * np.sqrt(3.0) * np.pi * gamma * l_P**2

    # Критическая плотность отскока LQC: rho_crit = 3 c^4 / (8 pi G gamma^2 Delta)
    rho_crit_formula1 = 3.0 * c**4 / (8.0 * np.pi * G * gamma**2 * Delta)
    rho_crit_formula2 = np.sqrt(3.0) * c**7 / (32.0 * np.pi**2 * gamma**3 * hbar * G**2)
    assert np.isclose(rho_crit_formula1, rho_crit_formula2, rtol=1e-14)
    rho_crit = rho_crit_formula1

    print("=" * 72)
    print("ЧИСЛЕННАЯ ВЕРИФИКАЦИЯ ЭТАПОВ 1 И 2: ОТСКОК LQC И РОЖДЕНИЕ ПАР БОГОЛЮБОВА")
    print("=" * 72)
    print(f"Параметр Барберо — Иммирци gamma     = {gamma:.6f}")
    print(f"Минимальный квант площади Delta      = {Delta:.6f} l_P^2")
    print(f"Критическая плотность rho_crit^LQC   = {rho_crit:.6f} rho_P")

    # ========================================================================
    # 2. СИМУЛЯЦИЯ ГОЛОНОМНОГО ОТСКОКА LQC (ДЛЯ ИЗЛУЧЕНИЯ / ПЛАЗМЫ w = 1/3)
    # ========================================================================
    # Аналитическое решение LQC для радиационно-доминированной плазмы (w = 1/3):
    # a(t) = a_min * (1 + (t / t_bounce)^2)^(1/4), где t_bounce = sqrt(3 / (32 pi G rho_crit))
    a_min = l_P
    t_bounce = np.sqrt(3.0 / (4.0 * kappa_E * rho_crit))

    def a_lqc(t):
        return a_min * (1.0 + (t / t_bounce) ** 2) ** 0.25

    def adot_lqc(t):
        return a_min * 0.25 * (1.0 + (t / t_bounce) ** 2) ** (-0.75) * (2.0 * t / t_bounce**2)

    def addot_lqc(t):
        u = 1.0 + (t / t_bounce) ** 2
        return a_min * (
            -0.1875 * u ** (-1.75) * (2.0 * t / t_bounce**2) ** 2
            + 0.5 * u ** (-0.75) / t_bounce**2
        )

    def rho_lqc(t):
        return rho_crit * (a_min / a_lqc(t)) ** 4

    # Численное интегрирование ОДУ Гамильтона LQC для перекрёстной проверки:
    # d(ln a)/dt = H = +/- sqrt((kappa_E / 3) * rho * (1 - rho / rho_crit))
    # d(theta)/dt = -(2 / (gamma * sqrt(Delta))) * sin^2(theta)  (для w = 1/3)
    t_span = (-10.0 * t_bounce, 10.0 * t_bounce)
    t_eval = np.linspace(t_span[0], t_span[1], 2001)

    # Начальные условия при t = t_span[0] < 0 (фаза сжатия: pi/2 < theta < pi)
    rho_init = rho_lqc(t_span[0])
    theta_init = np.pi - np.arcsin(np.sqrt(rho_init / rho_crit))
    a_init = a_lqc(t_span[0])

    def lqc_ode(t, y):
        a_val, theta_val = y
        H_val = (np.sin(theta_val) * np.cos(theta_val)) / (gamma * np.sqrt(Delta))
        da_dt = a_val * H_val
        dtheta_dt = -(2.0 / (gamma * np.sqrt(Delta))) * (np.sin(theta_val) ** 2)
        return [da_dt, dtheta_dt]

    sol_lqc = solve_ivp(
        lqc_ode, t_span, [a_init, theta_init], t_eval=t_eval, method="DOP853", rtol=1e-12, atol=1e-14
    )

    a_num = sol_lqc.y[0]
    theta_num = sol_lqc.y[1]
    rho_num = rho_crit * (np.sin(theta_num) ** 2)
    H_num = (np.sin(theta_num) * np.cos(theta_num)) / (gamma * np.sqrt(Delta))

    # Проверка тождества Фридмана — LQC из Lean 4 (`derive_lqc_friedmann_bounce_from_holonomy`):
    lhs_G00 = 3.0 * H_num**2
    rhs_G00 = kappa_E * rho_num * (1.0 - rho_num / rho_crit)
    max_friedmann_err = np.max(np.abs(lhs_G00 - rhs_G00))
    idx_bounce = np.argmin(np.abs(t_eval))

    print(f"Макс. невязка ур-я Фридмана LQC      = {max_friedmann_err:.3e}")
    print(f"Скорость сжатия в точке отскока ȧ(0) = {a_num[idx_bounce]*H_num[idx_bounce]:.3e}")
    print(f"Плотность в точке отскока ρ(0)/ρ_crit= {rho_num[idx_bounce]/rho_crit:.12f}")

    # ========================================================================
    # 3. ИНТЕГРИРОВАНИЕ МОД БОГОЛЮБОВА В КОНФОРМНОМ ВРЕМЕНИ (ЭФФЕКТ ПАРКЕРА)
    # ========================================================================
    # Переход к конформному времени d(eta) = dt / a(t)
    # Уравнение для конформных мод: chi_k''(eta) + (k^2 - a''(eta)/a(eta)) chi_k(eta) = 0
    # Где a''(eta)/a(eta) = a(t)*a_ddot(t) + a_dot(t)^2
    eta_grid = np.zeros_like(t_eval)
    dt = t_eval[1] - t_eval[0]
    for i in range(1, len(t_eval)):
        eta_grid[i] = eta_grid[i - 1] + 0.5 * dt * (1.0 / a_lqc(t_eval[i - 1]) + 1.0 / a_lqc(t_eval[i]))
    eta_grid -= eta_grid[idx_bounce]  # центрируем eta = 0 в точке отскока

    # Эффективный потенциал кривизны V_eff(eta) = a''(eta) / a(eta)
    V_eff_grid = a_lqc(t_eval) * addot_lqc(t_eval) + adot_lqc(t_eval) ** 2

    def V_eff_interp(eta):
        return np.interp(eta, eta_grid, V_eff_grid)

    eta_start, eta_end = eta_grid[0], eta_grid[-1]
    k_modes = np.linspace(0.15, 2.5, 45)
    n_k_list = []
    S_vN_list = []
    wronskian_err_list = []

    for k in k_modes:
        # Вакуум Банча — Дэвиса при eta -> -inf:
        # chi_k(eta) = exp(-i k eta) / sqrt(2 k), chi_k'(eta) = -i k * chi_k(eta)
        chi0 = np.exp(-1j * k * eta_start) / np.sqrt(2.0 * k)
        dchi0 = -1j * k * chi0
        y0 = [chi0.real, chi0.imag, dchi0.real, dchi0.imag]

        def mode_ode(eta, state):
            xr, xi, dxr, dxi = state
            omega2 = k**2 - V_eff_interp(eta)
            return [dxr, dxi, -omega2 * xr, -omega2 * xi]

        sol_mode = solve_ivp(
            mode_ode, (eta_start, eta_end), y0, method="DOP853", rtol=1e-11, atol=1e-13
        )
        xr_f, xi_f, dxr_f, dxi_f = sol_mode.y[:, -1]
        chi_f = xr_f + 1j * xi_f
        dchi_f = dxr_f + 1j * dxi_f

        # Проекция на положительно- и отрицательно-частотные моды в out-вакууме:
        # chi_f = alpha_k * exp(-i k eta_end)/sqrt(2k) + beta_k * exp(+i k eta_end)/sqrt(2k)
        u_out = np.exp(-1j * k * eta_end) / np.sqrt(2.0 * k)
        du_out = -1j * k * u_out
        alpha_k = 1j * (np.conj(u_out) * dchi_f - np.conj(du_out) * chi_f)
        beta_k = -1j * (u_out * dchi_f - du_out * chi_f)


        # Проверка канонического тождества Боголюбова |alpha_k|^2 - |beta_k|^2 = 1
        w_err = abs((abs(alpha_k) ** 2 - abs(beta_k) ** 2) - 1.0)
        wronskian_err_list.append(w_err)

        # Плотность рождённых квазичастиц n_k = |beta_k|^2 = sinh^2(r_k)
        n_k = abs(beta_k) ** 2
        n_k_list.append(n_k)

        # Энтропия фон Неймана двухмодового сжатого состояния:
        # S_vN(n_k) = (1 + n_k) ln(1 + n_k) - n_k ln(n_k)
        if n_k > 1e-15:
            s_vn = (1.0 + n_k) * np.log(1.0 + n_k) - n_k * np.log(n_k)
        else:
            s_vn = 0.0
        S_vN_list.append(s_vn)

    n_k_arr = np.array(n_k_list)
    S_vN_arr = np.array(S_vN_list)
    max_w_err = np.max(wronskian_err_list)
    total_particles = np.trapezoid(n_k_arr * k_modes**2, k_modes) / (2.0 * np.pi**2)
    total_entropy = np.trapezoid(S_vN_arr * k_modes**2, k_modes) / (2.0 * np.pi**2)

    print(f"Макс. ошибка тождества |α|²-|β|²=1   = {max_w_err:.3e}")
    print(f"Интегральная плотность частиц n_tot  = {total_particles:.6f} l_P^-3")
    print(f"Интегральная энтропия Паркера S_vN   = {total_entropy:.6f} k_B / l_P^3 > 0")
    print("=" * 72)

    # ========================================================================
    # 4. ПОСТРОЕНИЕ 4-ПАНЕЛЬНОГО ГРАФИКА ВЕРИФИКАЦИИ
    # ========================================================================
    os.makedirs("figures", exist_ok=True)
    fig, axes = plt.subplots(2, 2, figsize=(12, 9), dpi=150)
    plt.subplots_adjust(hspace=0.32, wspace=0.25)

    # Панель 1: Масштабный фактор a(t) и остановка коллапса в точке отскока
    ax1 = axes[0, 0]
    ax1.plot(t_eval / t_bounce, a_num / l_P, color="#1f77b4", lw=2.2, label=r"$a(t)/\ell_P$ (LQC)")
    ax1.axhline(1.0, color="#d62728", ls="--", lw=1.2, label=r"Планковский барьер $a_{\min} = \ell_P$")
    ax1.axvline(0.0, color="gray", ls=":", lw=1.0)
    ax1.set_title("1. Упругий отскок горловины LQC ($\\dot{a}(0)=0$)", fontsize=11, fontweight="bold")
    ax1.set_xlabel(r"Время $t / t_{\mathrm{bounce}}$")
    ax1.set_ylabel(r"Радиус горловины $a / \ell_P$")
    ax1.legend(frameon=True, fontsize=9)
    ax1.grid(True, alpha=0.3)

    # Панель 2: Эволюция плотности энергии rho(t) / rho_crit^LQC
    ax2 = axes[0, 1]
    ax2.plot(t_eval / t_bounce, rho_num / rho_crit, color="#ff7f0e", lw=2.2, label=r"$\rho(t) / \rho_{\mathrm{crit}}^{\mathrm{LQC}}$")
    ax2.axhline(1.0, color="#d62728", ls="--", lw=1.2, label=r"Предел LQG $\rho_{\mathrm{crit}}^{\mathrm{LQC}}$")
    ax2.set_title("2. Насыщение плотности энергии на пороге LQG", fontsize=11, fontweight="bold")
    ax2.set_xlabel(r"Время $t / t_{\mathrm{bounce}}$")
    ax2.set_ylabel(r"Нормированная плотность $\rho / \rho_{\mathrm{crit}}^{\mathrm{LQC}}$")
    ax2.legend(frameon=True, fontsize=9)
    ax2.grid(True, alpha=0.3)

    # Панель 3: Спектр рождённых квазичастиц Боголюбова n_k = |beta_k|^2 = sinh^2(r_k)
    ax3 = axes[1, 0]
    ax3.semilogy(k_modes, n_k_arr, color="#2ca02c", lw=2.2, marker="o", markersize=3, label=r"$n_k = |\beta_k|^2 = \sinh^2 r_k$")
    ax3.set_title("3. Спектр рождения пар Боголюбова (эффект Паркера)", fontsize=11, fontweight="bold")
    ax3.set_xlabel(r"Волновое число моды $k \cdot \ell_P$")
    ax3.set_ylabel(r"Число рождённых частиц $n_k$")
    ax3.legend(frameon=True, fontsize=9)
    ax3.grid(True, which="both", alpha=0.3)

        # Панель 4: Спектральная энтропия фон Неймана S_vN(n_k) > 0
    ax4 = axes[1, 1]
    ax4.plot(k_modes, S_vN_arr, color="#9467bd", lw=2.2, label=r"$S_{\mathrm{vN}}(n_k) = (1+n_k)\ln(1+n_k) - n_k\ln n_k$")
    ax4.fill_between(k_modes, 0, S_vN_arr, color="#9467bd", alpha=0.18)
    ax4.set_title(r"4. Энтропия запутанности фон Неймана $S_{\mathrm{vN}}(k) > 0$", fontsize=11, fontweight="bold")
    ax4.set_xlabel(r"Волновое число моды $k \cdot \ell_P$")
    ax4.set_ylabel(r"Энтропия моды $S_{\mathrm{vN}}(k)$")
    ax4.legend(frameon=True, fontsize=9)
    ax4.grid(True, alpha=0.3)

    fig.suptitle(
        f"Численная верификация LQC-отскока и рождения частиц Боголюбова (γ = {gamma:.4f})",
        fontsize=13,
        fontweight="bold",
        y=0.98,
    )
    out_path = "figures/lqc_bogoliubov_bounce.png"
    plt.savefig(out_path, bbox_inches="tight")
    print(f"График сохранён в: {out_path}")


if __name__ == "__main__":
    run_lqc_bogoliubov_verification()
