import numpy as np
import matplotlib.pyplot as plt
from pathlib import Path

Path("simulations").mkdir(exist_ok=True)
Path("figures").mkdir(exist_ok=True)

# 1. Физические константы и волновое число излома из интегрирования Муханова — Сасаки (Раздел 6)
c_light = 2.99792458e8
l_P = 1.616255e-35
k_break_phys = 0.0631 / l_P  # м^-1 в момент отскока LQC
f_bounce = c_light * k_break_phys / (2.0 * np.pi)  # ~ 1.86e41 Гц

# 2. Красное смещение от конца инфляции до сегодняшнего дня (сохранение энтропии):
# a_end / a_0 = (g_*0 / g_*reh)^(1/3) * (T_CMB / T_reh)
T_CMB_GeV = 2.348e-13          # 2.725 K в ГэВ
g_factor = (3.91 / 106.75)**(1.0 / 3.0)

def present_freq(N_e, T_reh_GeV):
    redshift_post = g_factor * (T_CMB_GeV / T_reh_GeV)
    return f_bounce * np.exp(-N_e) * redshift_post

N_e = np.linspace(30.0, 72.0, 500)

# Два стандартных физических сценария разогрева (Reheating):
# А) Канонический разогрев на масштабе ТВО (T_reh = 10^15 ГэВ)
# Б) Низкотемпературный разогрев (T_reh = 10^4 ГэВ, допустимый минимум перед нуклеосинтезом)
f_gut = present_freq(N_e, 1e15)
f_low = present_freq(N_e, 1e4)

def exact_Ne_window(f_min, f_max, T_reh_GeV):
    redshift_post = g_factor * (T_CMB_GeV / T_reh_GeV)
    N_min = np.log(f_bounce * redshift_post / f_max)
    N_max = np.log(f_bounce * redshift_post / f_min)
    return N_min, N_max

print("=== ЧЕСТНЫЙ ВЫВОД ИЗ ПЕРВЫХ ПРИНЦИПОВ (k_break = 0.0631 l_P^-1) ===")
print(f"Частота моды при отскоке: f_bounce = {f_bounce:.2e} Гц")
print(f"[T_reh = 10^15 ГэВ (ТВО)]:")
print(f"  Окно CMB (10^-18 - 10^-16 Гц): N_e ∈ [{exact_Ne_window(1e-18, 1e-16, 1e15)[0]:.2f}, {exact_Ne_window(1e-18, 1e-16, 1e15)[1]:.2f}]")
print(f"  Окно PTA/NANOGrav (10^-9 - 10^-7 Гц): N_e ∈ [{exact_Ne_window(1e-9, 1e-7, 1e15)[0]:.2f}, {exact_Ne_window(1e-9, 1e-7, 1e15)[1]:.2f}]")
print(f"  Окно LISA (10^-4 - 10^-1 Гц): N_e ∈ [{exact_Ne_window(1e-4, 1e-1, 1e15)[0]:.2f}, {exact_Ne_window(1e-4, 1e-1, 1e15)[1]:.2f}]")
print(f"[T_reh = 10^4 ГэВ (низкий разогрев)]:")
print(f"  Окно LISA (10^-4 - 10^-1 Гц): N_e ∈ [{exact_Ne_window(1e-4, 1e-1, 1e4)[0]:.2f}, {exact_Ne_window(1e-4, 1e-1, 1e4)[1]:.2f}]")

fig, ax = plt.subplots(figsize=(9.8, 5.0))
ax.semilogy(N_e, f_gut, color='navy', lw=2.5, label=r'Разогрев ТВО ($T_{\mathrm{reh}} = 10^{15}\text{ ГэВ}$)')
ax.semilogy(N_e, f_low, color='darkred', lw=2.2, ls='--', label=r'Низкий разогрев ($T_{\mathrm{reh}} = 10^{4}\text{ ГэВ}$)')

ax.axhspan(1e-4, 1e-1, color='teal', alpha=0.18, label='Полоса LISA ($10^{-4} - 10^{-1}$ Гц)')
ax.axhspan(1e-9, 1e-7, color='darkorange', alpha=0.18, label='Полоса NANOGrav / PTA ($10^{-9} - 10^{-7}$ Гц)')
ax.axhspan(1e-18, 1e-16, color='purple', alpha=0.14, label='Масштабы CMB-S4 / LiteBIRD ($10^{-18} - 10^{-16}$ Гц)')

ax.set_title(r'Честный космологический перенос излома LQC ($k_{\mathrm{break}} = 0.0631\,\ell_P^{-1}$) из первых принципов')
ax.set_xlabel(r'Число $e$-фолдингов расширения от отскока до конца инфляции $N_e$')
ax.set_ylabel(r'Современная частота излома $f_{\mathrm{today}}$ [Гц]')
ax.set_ylim(1e-19, 1e2)
ax.grid(True, which='both', alpha=0.3)
ax.legend(loc='upper right', fontsize=8.5)

plt.tight_layout()
plt.savefig("figures/v2_lqc_efolds_transfer_map.pdf", dpi=300)
plt.savefig("figures/v2_lqc_efolds_transfer_map.png", dpi=200)
print("✅ Честный график сохранён: figures/v2_lqc_efolds_transfer_map.pdf")
