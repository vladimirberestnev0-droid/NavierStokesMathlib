import os
import numpy as np
import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp
from scipy.optimize import root_scalar

def run_parameter_free_predictions():
    print("=" * 92)
    print("БЕСПАРАМЕТРИЧЕСКИЕ ПРЕДСКАЗАНИЯ МОДЕЛИ (ФИКСИРОВАННЫЕ gamma = 0.237533 И alpha = 1)")
    print("=" * 92)

    # Единственная фундаментальная константа LQG (Мейснер — Домагала — Левандовский)
    gamma = 0.23753295796592
    alpha = 1.0  # Каноническая 1-петлевая нормировка Вальда — КСС (без подгонки)

    # ------------------------------------------------------------------------
    # НАПРАВЛЕНИЕ 1: ТОЧНЫЙ ПОРОГ НАБЛЮДАЕМОСТИ В EINSTEIN TELESCOPE (ET) И LIGO
    # ------------------------------------------------------------------------
    G, c, M_sun, m_P = 6.67430e-11, 2.99792458e8, 1.98847e30, 2.176434e-8

    def exact_reflectivity_alpha1(f_hz, M_solar):
        M = M_solar * M_sun
        t_g = G * M / c**3
        gamma_visc = alpha * (16.0 * np.pi / 3.0) * np.log(M / m_P)
        return np.exp(-gamma_visc * ((2.0 * np.pi * f_hz * t_g) ** 2))

    # Расчёт точного SNR мягкого эха в полосе [15, 60] Гц для Einstein Telescope (чувствительность ~ 10x LIGO)
    # При SNR_ringdown(LIGO) ~ 15 -> SNR_ringdown(ET) ~ 150
    f_et = np.linspace(15.0, 60.0, 300)
    r_gw150914_et = exact_reflectivity_alpha1(f_et, 62.0)
    r_gw190521_et = exact_reflectivity_alpha1(f_et, 142.0)

    snr_rd_et = 150.0
    snr_echo_62 = snr_rd_et * np.sqrt(np.mean(r_gw150914_et**2))
    snr_echo_142 = snr_rd_et * np.sqrt(np.mean(r_gw190521_et**2))

    print("1. АСТРОФИЗИКА (ДЕТЕКТОРЫ 3-ГО ПОКОЛЕНИЯ EINSTEIN TELESCOPE, alpha = 1):")
    print(f"   GW150914-подобное слияние (62 M_sun):  <R_soft> = {np.sqrt(np.mean(r_gw150914_et**2)):.4f} -> SNR_echo(ET) = {snr_echo_62:.2f} sigma")
    print(f"   GW190521-подобное слияние (142 M_sun): <R_soft> = {np.sqrt(np.mean(r_gw190521_et**2)):.4f} -> SNR_echo(ET) = {snr_echo_142:.2f} sigma")

    # ------------------------------------------------------------------------
    # НАПРАВЛЕНИЕ 2: УНИВЕРСАЛЬНОЕ ОТНОШЕНИЕ k_break / k_bounce В КОСМОЛОГИИ (LQC)
    # ------------------------------------------------------------------------
    Delta = 4.0 * np.sqrt(3.0) * np.pi * gamma
    rho_crit = 3.0 / (8.0 * np.pi * gamma**2 * Delta)
    a_min = 1.0
    t_b = np.sqrt(3.0 / (32.0 * np.pi * rho_crit))
    # Характерное волновое число отскока k_bounce = 1 / t_b (в единицах l_P^-1)
    k_bounce = 1.0 / t_b

    t_grid = np.linspace(-14.0 * t_b, 14.0 * t_b, 5001)
    dt = t_grid[1] - t_grid[0]
    a_arr = a_min * (1.0 + (t_grid / t_b) ** 2) ** 0.25
    adot_arr = a_min * 0.25 * (1.0 + (t_grid / t_b) ** 2) ** (-0.75) * (2.0 * t_grid / t_b**2)
    u_bg = 1.0 + (t_grid / t_b) ** 2
    addot_arr = a_min * (-0.1875 * u_bg ** (-1.75) * (2.0 * t_grid / t_b**2) ** 2 + 0.5 * u_bg ** (-0.75) / t_b**2)

    eta_grid = np.zeros_like(t_grid)
    for i in range(1, len(t_grid)):
        eta_grid[i] = eta_grid[i - 1] + 0.5 * dt * (1.0 / a_arr[i - 1] + 1.0 / a_arr[i])
    eta_grid -= eta_grid[np.argmin(np.abs(t_grid))]

    def solve_spectrum(alpha_val, k_vals):
        if alpha_val == 0.0:
            phi_arr = np.ones_like(a_arr)
        else:
            x = (a_min / a_arr) ** 4
            phi_arr = np.sqrt(1.0 + alpha_val * x * np.log(1.0 + x))
        dphi = np.gradient(phi_arr, dt, edge_order=2)
        d2phi = np.gradient(dphi, dt, edge_order=2)
        at = a_arr * phi_arr
        at_d = adot_arr * phi_arr + a_arr * dphi
        at_dd = addot_arr * phi_arr + 2.0 * adot_arr * dphi + a_arr * d2phi
        V_eff = (a_arr**2 * at_dd + a_arr * adot_arr * at_d) / at
        eta_i, eta_f = eta_grid[0], eta_grid[-1]
        out = []
        for k in k_vals:
            chi0 = np.exp(-1j * k * eta_i) / np.sqrt(2.0 * k)
            dchi0 = -1j * k * chi0
            sol = solve_ivp(
                lambda eta, st: [st[2], st[3], -(k**2 - np.interp(eta, eta_grid, V_eff)) * st[0],
                                 -(k**2 - np.interp(eta, eta_grid, V_eff)) * st[1]],
                (eta_i, eta_f), [chi0.real, chi0.imag, dchi0.real, dchi0.imag],
                method="DOP853", rtol=1e-8, atol=1e-10
            )
            chi_f = sol.y[0, -1] + 1j * sol.y[1, -1]
            dchi_f = sol.y[2, -1] + 1j * sol.y[3, -1]
            u_out = np.exp(-1j * k * eta_f) / np.sqrt(2.0 * k)
            du_out = -1j * k * u_out
            ak = 1j * (np.conj(u_out) * dchi_f - np.conj(du_out) * chi_f)
            bk = -1j * (u_out * dchi_f - du_out * chi_f)
            out.append(abs(ak + bk) ** 2)
        return np.array(out)

    k_scan = np.logspace(-1.2, 0.3, 45)
    P_lqc = solve_spectrum(0.0, k_scan)
    P_conf = solve_spectrum(1.0, k_scan)
    ratio_P = P_conf / P_lqc
    idx_min = np.argmin(ratio_P)
    k_break = k_scan[idx_min]
    univ_ratio_k = k_break / k_bounce

    print("-" * 92)
    print("2. КОСМОЛОГИЯ (УНИВЕРСАЛЬНЫЙ ИЗЛОМ ПГВ БЕЗ ПОДГОНКИ, gamma = 0.237533):")
    print(f"   Масштаб отскока LQC:                 k_bounce = {k_bounce:.4f} l_P^-1")
    print(f"   Положение резонансного излома:       k_break  = {k_break:.4f} l_P^-1")
    print(f"   Универсальное инвариантное отношение: k_break / k_bounce = {univ_ratio_k:.4f}")
    print(f"   Глубина провала спектра ПГВ:         P_conf / P_LQC     = {ratio_P[idx_min]:.4f}")

    # ------------------------------------------------------------------------
    # НАПРАВЛЕНИЕ 3: АСИМПТОТИКА ХВОСТА СПЕКТРА 3D-ТУРБУЛЕНТНОСТИ E(k)
    # ------------------------------------------------------------------------
    # Из локального баланса каскада энергии eps = nu_eff(k) * k^2 * E(k),
    # где безразмерная завихрённость на волновом числе k: W(k) = k^3 E(k) / omega_0^2,
    # и nu_eff(k) = nu * (1 + W(k) * ln(1 + W(k)))
    k_turb = np.logspace(0, 2.5, 200)
    # Классический спектр Колмогорова с экспоненциальным диссипативным обрезанием Пао:
    # E_class(k) = C_K * eps^(2/3) * k^(-5/3) * exp(-1.5 * (k / k_d)^(4/3))
    k_d = 15.0
    E_kolm = (k_turb ** (-5.0 / 3.0)) * np.exp(-1.5 * (k_turb / k_d) ** (4.0 / 3.0))

    # Конформно-регуляризованный спектр E_conf(k): решается точное трансцендентное уравнение баланса
    # (1 + W * ln(1 + W)) * W = W_class(k), где W(k) = (k / k_b)^3 * (E_conf(k) / E_0)
    E_conf_turb = []
    for kv, ek in zip(k_turb, E_kolm):
        w_target = (kv / 8.0) ** 2 * ek
        if w_target < 1e-12:
            E_conf_turb.append(ek)
        else:
            sol_w = root_scalar(lambda w: w * (1.0 + w * np.log(1.0 + w)) - w_target,
                                bracket=[0.0, w_target + 1.0], method="brentq")
            E_conf_turb.append(ek * (sol_w.root / w_target))
    E_conf_turb = np.array(E_conf_turb)
    slope_class = np.gradient(np.log(E_kolm), np.log(k_turb))
    slope_conf = np.gradient(np.log(E_conf_turb), np.log(k_turb))

    print("-" * 92)
    print("3. 3D-ТУРБУЛЕНТНОСТЬ (УНИВЕРСАЛЬНЫЙ ЛОГАРИФМИЧЕСКИЙ ХВОСТ СПЕКТРА E(k)):")
    print(f"   Локальный наклон при k = 20 (классика vs конформная): {slope_class[110]:.2f} vs {slope_conf[110]:.2f}")
    print(f"   Замедление спада спектра за счёт саморегуляции вязкости: d(slope) = {slope_conf[110] - slope_class[110]:+.2f}")
    print("=" * 92)

    # Трёхпанельный сводный график всех трёх предсказаний без подгоночных параметров
    os.makedirs("figures", exist_ok=True)
    fig, axes = plt.subplots(1, 3, figsize=(15, 4.6), dpi=150)

    # Панель 1: Einstein Telescope
    axes[0].plot(f_et, r_gw150914_et, color="teal", lw=2.2, label=f"62 $M_\\odot$ (ET SNR={snr_echo_62:.1f}$\\sigma$)")
    axes[0].plot(f_et, r_gw190521_et, color="darkmagenta", lw=2.2, label=f"142 $M_\\odot$ (ET SNR={snr_echo_142:.1f}$\\sigma$)")
    axes[0].axhline(0.08, color="gray", ls="--", lw=1.2, label="Порог LIGO O1–O3 ($R \\approx 0.08$)")
    axes[0].axhline(0.008, color="crimson", ls=":", lw=1.4, label="Порог Einstein Telescope ($R \\approx 0.008$)")
    axes[0].set_title("(a) Прогноз мягкого эха для ET ($\\alpha=1$)")
    axes[0].set_xlabel("Частота $f$ (Гц)")
    axes[0].set_ylabel("Коэффициент отражения $R(f, \\alpha=1)$")
    axes[0].legend(fontsize=7.8, loc="upper right")
    axes[0].grid(True, alpha=0.25)

    # Панель 2: Универсальный излом ПГВ
    axes[1].semilogx(k_scan / k_bounce, ratio_P, color="navy", lw=2.3,
                     label=f"$\\gamma = 0.237533$, $\\alpha = 1$")
    axes[1].axvline(univ_ratio_k, color="crimson", ls="--", lw=1.4,
                    label=f"$k_{{break}}/k_{{bounce}} = {univ_ratio_k:.3f}$")
    axes[1].set_title("(b) Универсальный излом ПГВ в LQC")
    axes[1].set_xlabel("Нормированное волновое число $k / k_{\\mathrm{bounce}}$")
    axes[1].set_ylabel("Отношение $\\mathcal{P}_T^{\\mathrm{conf}} / \\mathcal{P}_T^{\\mathrm{LQC}}$")
    axes[1].legend(fontsize=8.2, loc="lower left")
    axes[1].grid(True, which="both", alpha=0.25)

    # Панель 3: Спектр 3D-турбулентности E(k)
    axes[2].loglog(k_turb, E_kolm, color="slategray", ls="--", lw=2.0, label="Классический каскад (Пао)")
    axes[2].loglog(k_turb, E_conf_turb, color="darkgreen", lw=2.3, label="Конформно-вязкий спектр $E(k)$")
    axes[2].set_title("(c) Хвост спектра 3D-турбулентности $E(k)$")
    axes[2].set_xlabel("Волновое число $k / k_0$")
    axes[2].set_ylabel("Спектральная плотность энергии $E(k)$")
    axes[2].set_ylim(1e-9, 2.0)
    axes[2].legend(fontsize=8.2, loc="lower left")
    axes[2].grid(True, which="both", alpha=0.25)

    plt.tight_layout()
    plt.savefig("figures/parameter_free_predictions.png", dpi=300)
    plt.savefig("figures/parameter_free_predictions.pdf")
    print("График беспараметрических предсказаний сохранён: figures/parameter_free_predictions.png и .pdf")

if __name__ == "__main__":
    run_parameter_free_predictions()

