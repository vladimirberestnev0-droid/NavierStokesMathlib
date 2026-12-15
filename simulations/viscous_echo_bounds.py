import os
import numpy as np
import matplotlib.pyplot as plt


def viscous_echo_reflectivity(f_hz, M_solar, alpha, R0=1.0):
    """
    Частотно-зависимый коэффициент отражения R(f, alpha) от диссипативного
    планковского барьера (1-петлевое действие Вальда + предел КСС).
    """
    G = 6.67430e-11
    c = 2.99792458e8
    M_sun = 1.98847e30
    m_planck = 2.176434e-8

    M = M_solar * M_sun
    t_g = G * M / c**3
    log_factor = np.log(M / m_planck)

    # Декремент вязкого затухания пропорционален 1-петлевой константе alpha и ln(M/m_P)
    gamma_visc = alpha * (16.0 * np.pi / 3.0) * log_factor
    omega_dimless = 2.0 * np.pi * f_hz * t_g
    return R0 * np.exp(-gamma_visc * (omega_dimless**2))


def run_step1_analysis():
    # Реальные наблюдательные ограничения из ligo_echo_check3.py (95% CL)
    events = [
        {"name": "GW150914 (O1)",  "M_f": 62.0,  "f_low": 40.0, "f_high": 300.0, "R_upper": 0.0917, "color": "teal"},
        {"name": "GW170814 (O2)",  "M_f": 53.2,  "f_low": 40.0, "f_high": 300.0, "R_upper": 0.0919, "color": "royalblue"},
        {"name": "GW190521 (O3a)", "M_f": 142.0, "f_low": 30.0, "f_high": 220.0, "R_upper": 0.0768, "color": "darkmagenta"},
    ]

    print("=" * 84)
    print("ЭТАП 1: ОЦЕНКА КВАНТОВОЙ ВЯЗКОСТИ ГОРИЗОНТА (1-ПЕТЛЕВОЙ КОНСТАНТЫ ALPHA) ПО ДАННЫМ LIGO")
    print("-" * 84)
    print(f"{'Event':<16} | {'M_f (M_sun)':<11} | {'R_upper(95%)':<12} | {'alpha_min (R0=1)':<16} | {'Soft-band R(35Hz)':<17}")
    print("-" * 84)

    alphas_grid = np.linspace(0.01, 5.0, 2000)
    alpha_bounds = []

    for ev in events:
        f_band = np.linspace(ev["f_low"], ev["f_high"], 400)
        r_eff_vs_alpha = np.array([
            np.sqrt(np.mean(viscous_echo_reflectivity(f_band, ev["M_f"], a, R0=1.0) ** 2))
            for a in alphas_grid
        ])
        valid_idx = np.where(r_eff_vs_alpha <= ev["R_upper"])[0]
        alpha_min = float(alphas_grid[valid_idx[0]]) if len(valid_idx) > 0 else np.nan
        alpha_bounds.append(alpha_min)

        r_soft = viscous_echo_reflectivity(35.0, ev["M_f"], alpha_min, R0=1.0)
        print(f"{ev['name']:<16} | {ev['M_f']:<11.1f} | {ev['R_upper']:<12.4f} | "
              f"alpha >= {alpha_min:<7.3f} | {r_soft:<17.4f}")

    print("=" * 84)

    os.makedirs("figures", exist_ok=True)
    fig, axes = plt.subplots(1, 2, figsize=(13, 5), dpi=150)

    f_plot = np.linspace(15.0, 250.0, 400)
    for ev, a_min in zip(events, alpha_bounds):
        r_curve = viscous_echo_reflectivity(f_plot, ev["M_f"], a_min, R0=1.0)
        axes[0].plot(f_plot, r_curve, lw=2.2, color=ev["color"],
                     label=f"{ev['name']} ($\\alpha_{{min}}={a_min:.2f}$)")
        axes[0].axhline(ev["R_upper"], ls=":", lw=1.2, color=ev["color"])

    axes[0].axvspan(20.0, 60.0, color="gold", alpha=0.22, label="Окно мягкого эха (20–60 Гц)")
    axes[0].set_title("(a) Спектр отражения $R(f, \\alpha)$ и окно мягкого эха")
    axes[0].set_xlabel("Частота гравитационной волны $f$ (Гц)")
    axes[0].set_ylabel("Эффективный коэффициент отражения $R(f)$")
    axes[0].set_ylim(0, 1.05)
    axes[0].legend(fontsize=8.5, loc="upper right")
    axes[0].grid(True, alpha=0.25)

    for ev in events:
        f_band = np.linspace(ev["f_low"], ev["f_high"], 300)
        r_a = [np.sqrt(np.mean(viscous_echo_reflectivity(f_band, ev["M_f"], a) ** 2)) for a in alphas_grid]
        axes[1].plot(alphas_grid, r_a, lw=2.0, color=ev["color"], label=ev["name"])
        axes[1].axhline(ev["R_upper"], ls="--", lw=1.1, color=ev["color"])

    axes[1].set_xlim(0, 1.5)
    axes[1].set_ylim(0, 0.5)
    axes[1].set_title("(b) Ограничение на 1-петлевой параметр вязкости $\\alpha$")
    axes[1].set_xlabel("1-петлевая константа Барвинского — Вилковыского $\\alpha$")
    axes[1].set_ylabel("Полосовая амплитуда отражения $\\langle R \\rangle_{\\mathrm{band}}$")
    axes[1].legend(fontsize=9, loc="upper right")
    axes[1].grid(True, alpha=0.25)

    plt.tight_layout()
    plt.savefig("figures/viscous_echo_bounds.png", dpi=300)
    plt.savefig("figures/viscous_echo_bounds.pdf")
    print("Графики Этапа 1 сохранены: figures/viscous_echo_bounds.png и .pdf")


if __name__ == "__main__":
    run_step1_analysis()
