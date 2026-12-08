import numpy as np
import matplotlib.pyplot as plt

# ============================================================================
# ЧАСТЬ 1: ПАРАМЕТРЫ МАКРОСКОПИЧЕСКОЙ СТАБИЛИЗАЦИИ (GrandUnifiedNavierStokes)
# ============================================================================
L = 1.0
c_P = 1.0 / (L ** 2)
nu = 0.05
C_BS = 1.0
E0 = 2.5

kappa_crit = C_BS / (nu * c_P)
print(f"c_P = {c_P:.4f}, kappa_crit = {kappa_crit:.2f}")

def dE_dt(E: float, kappa: float) -> float:
    if E > 1e6 or np.isnan(E):
        return np.nan
    stretch = C_BS * (E ** 2) * np.log(1.0 + E)
    phi_min_sq = 1.0 + kappa * E * np.log(1.0 + E)
    diss = nu * phi_min_sq * (c_P * E)
    return stretch - diss

def integrate_enstrophy(kappa: float, t_max: float = 1.2, dt: float = 1e-4):
    steps = int(t_max / dt)
    t_grid = np.linspace(0.0, t_max, steps + 1)
    E_grid = np.full(steps + 1, np.nan)
    E_grid[0] = E0
    blowup_time = None

    for i in range(steps):
        E = E_grid[i]
        if np.isnan(E) or E > 50.0:
            blowup_time = t_grid[i]
            break
        k1 = dE_dt(E, kappa)
        k2 = dE_dt(E + 0.5 * dt * k1, kappa)
        k3 = dE_dt(E + 0.5 * dt * k2, kappa)
        k4 = dE_dt(E + dt * k3, kappa)
        E_next = E + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)

        if np.isnan(E_next) or E_next > 50.0:
            blowup_time = t_grid[i + 1]
            break
        E_grid[i + 1] = max(0.0, E_next)

    return t_grid, E_grid, blowup_time

scenarios = [
    (0.0,  "Классический Н–С (κ = 0): Взрыв", "#d62728", "-", 2.4),
    (10.0, "Докритический (κ = 10): Взрыв", "#ff7f0e", "--", 2.0),
    (20.0, "Порог (κ = 20 = κ_crit): Срыв", "#2ca02c", "-", 2.4),
    (35.0, "Сверхкритический (κ = 35): Затухание", "#1f77b4", "-.", 2.2),
]

# ============================================================================
# ПОСТРОЕНИЕ 3-ПАНЕЛЬНОЙ ФАЗОВОЙ ДИАГРАММЫ
# ============================================================================
fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(19, 5.6), dpi=150)

# --- Панель 1: Эволюция энстрофии E(t) ---
for kappa, label, color, ls, lw in scenarios:
    t, E, t_blow = integrate_enstrophy(kappa)
    ax1.plot(t, E, label=label, color=color, linestyle=ls, linewidth=lw)
    if t_blow is not None:
        ax1.axvline(t_blow, color=color, linestyle=":", alpha=0.6)
        ax1.text(t_blow + 0.015, 21.5, f"t* ≈ {t_blow:.2f}", color=color, fontsize=8.5, fontweight="bold")

ax1.axhline(E0, color="gray", linestyle=":", linewidth=1.2, label="Барьер E(0) = 2.5")
ax1.set_title("1. Эволюция энстрофии E(t)\n(Срыв взрыва Алпёге–Бакмастера)", fontsize=11, fontweight="bold")
ax1.set_xlabel("Время t")
ax1.set_ylabel("Энстрофия E(t)")
ax1.set_xlim(0, 1.2)
ax1.set_ylim(0, 25.0)
ax1.grid(True, linestyle="--", alpha=0.4)
ax1.legend(loc="upper right", fontsize=8)

# --- Панель 2: Фазовый баланс dE/dt ---
E_phase = np.linspace(0.0, 5.0, 400)
for kappa, label, color, ls, lw in scenarios:
    dE_vals = [dE_dt(e, kappa) for e in E_phase]
    ax2.plot(E_phase, dE_vals, label=f"κ = {kappa:.0f}", color=color, linestyle=ls, linewidth=lw)

ax2.axhline(0.0, color="black", linewidth=1.2)
ax2.fill_between(E_phase, -15, 0, color="#2ca02c", alpha=0.07, label="Регулярность (E'(t) ≤ 0)")
ax2.set_title("2. Фазовый баланс dE/dt\nStretch(E) − Diss(E)", fontsize=11, fontweight="bold")
ax2.set_xlabel("Текущая энстрофия E")
ax2.set_ylabel("Скорость изменения dE/dt")
ax2.set_xlim(0, 5.0)
ax2.set_ylim(-10.0, 15.0)
ax2.grid(True, linestyle="--", alpha=0.4)
ax2.legend(loc="upper left", fontsize=8.5)

# --- Панель 3: Субпланковский переход (sub_planckian_witness.lean) ---
ratio = np.linspace(0.45, 2.0, 500)  # x = a / l_P
phi_sq_trap = 1.0 + (1.0 / ratio ** 2) * np.log(1.0 + 1.0 / ratio ** 2)
phi_sq_inv = 1.0 + (1.0 / ratio ** 2) * np.log(ratio)
barrier_val = 1.0 + np.log(2.0)

ax3.plot(ratio, phi_sq_trap, color="#9467bd", linewidth=2.4,
         label="Сценарий А: Сверхвязкая ловушка φ²(a)")
ax3.plot(ratio, phi_sq_inv, color="#d62728", linestyle="--", linewidth=2.4,
         label="Сценарий Б: Инверсия φ²_sub(a)")

ax3.axvline(1.0, color="black", linestyle="-.", linewidth=1.5, label="Планковский барьер (a = ℓ_P)")
ax3.axhline(barrier_val, color="#2ca02c", linestyle=":", linewidth=1.3,
            label=f"Порог барьера 1 + ln 2 ≈ {barrier_val:.2f}")
ax3.axhline(0.0, color="gray", linewidth=1.0)

ax3.fill_between(ratio, -4.0, 0.0, where=(ratio < 1.0), color="#d62728", alpha=0.08,
                 label="Зона антивязкости (φ²_sub < 0)")
ax3.axvspan(0.45, 1.0, color="#9467bd", alpha=0.04)

ax3.set_title("3. Поведение вязкости вокруг a = ℓ_P\n(Субпланковский фазовый переход)", fontsize=11, fontweight="bold")
ax3.set_xlabel("Относительный радиус горловины a / ℓ_P")
ax3.set_ylabel("Эффективный фактор вязкости φ²")
ax3.set_xlim(0.45, 2.0)
ax3.set_ylim(-3.5, 8.5)
ax3.grid(True, linestyle="--", alpha=0.4)
ax3.legend(loc="upper right", fontsize=7.8)

plt.tight_layout()
plt.savefig("navier_stokes_conformal_phase_transition.png", dpi=300)
print("Обновлённый 3-панельный график сохранён: navier_stokes_conformal_phase_transition.png")
plt.show()
