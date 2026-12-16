import numpy as np
import matplotlib.pyplot as plt
from pathlib import Path

Path("simulations").mkdir(exist_ok=True)
Path("figures").mkdir(exist_ok=True)

# Опорная калибровка (Аштекар — Агулло): N_ref = 64.5 e-фолдингов от отскока LQC
# выводит k_break / k_bounce = 0.0170 в максимум чувствительности LISA (f_ref = 3e-3 Гц)
f_ref = 3.0e-3
N_ref = 64.5

N_e = np.linspace(50.0, 88.0, 500)
f_today = f_ref * np.exp(-(N_e - N_ref))

# Точные границы окон по доказанной в Lean 4 теореме detector_band_efolds_window_iff:
def efolds_interval(f_min, f_max):
    return N_ref - np.log(f_max / f_ref), N_ref - np.log(f_min / f_ref)

N_lisa_min, N_lisa_max = efolds_interval(1e-4, 1e-1)
N_pta_min, N_pta_max   = efolds_interval(1e-9, 1e-7)
N_cmb_min, N_cmb_max   = efolds_interval(1e-18, 1e-16)

print(f"Окно LISA (10^-4 – 10^-1 Гц): N_e ∈ [{N_lisa_min:.2f}, {N_lisa_max:.2f}]")
print(f"Окно PTA/NANOGrav (10^-9 – 10^-7 Гц): N_e ∈ [{N_pta_min:.2f}, {N_pta_max:.2f}]")
print(f"Окно CMB B-мод (10^-18 – 10^-16 Гц): N_e ∈ [{N_cmb_min:.2f}, {N_cmb_max:.2f}]")

fig, ax = plt.subplots(figsize=(9.5, 4.8))
ax.semilogy(N_e, f_today, color='navy', lw=2.5, label=r'Частота излома $f_{\mathrm{break}}(N_e)$ ($k_{\mathrm{break}}/k_{\mathrm{bounce}} = 0.0170$)')

# Полосы детекторов
ax.axhspan(1e-4, 1e-1, color='teal', alpha=0.18, label=rf'Полоса LISA ($N_e \in [{N_lisa_min:.1f}, {N_lisa_max:.1f}]$)')
ax.axhspan(1e-9, 1e-7, color='darkorange', alpha=0.18, label=rf'Полоса NANOGrav / PTA ($N_e \in [{N_pta_min:.1f}, {N_pta_max:.1f}]$)')
ax.axhspan(1e-18, 1e-16, color='purple', alpha=0.14, label=rf'Масштабы CMB-S4 / LiteBIRD ($N_e \in [{N_cmb_min:.1f}, {N_cmb_max:.1f}]$)')

ax.scatter([N_ref], [f_ref], color='crimson', zorder=5, s=65)
ax.annotate(r'Канонический отскок LQC ($N_e = 64.5$)' + '\n' + r'$f_{\mathrm{break}} = 3.0\text{ мГц}$ (пик LISA)',
            xy=(N_ref, f_ref), xytext=(52.0, 2e-5),
            arrowprops=dict(arrowstyle='->', color='crimson'), fontsize=9, color='crimson')

ax.set_title(r'Космологическая карта переноса излома LQC ($k_{\mathrm{break}}/k_{\mathrm{bounce}} = 0.0170$) по числу $e$-фолдингов $N_e$')
ax.set_xlabel(r'Полное число $e$-фолдингов расширения от квантового отскока $N_e = \ln(a_{\mathrm{end}}/a_{\mathrm{bounce}})$')
ax.set_ylabel(r'Современная частота излома $f_{\mathrm{break}}$ [Гц]')
ax.set_ylim(1e-19, 1e1)
ax.grid(True, which='both', alpha=0.3)
ax.legend(loc='upper right', fontsize=8.5)

plt.tight_layout()
plt.savefig("figures/v2_lqc_efolds_transfer_map.pdf", dpi=300)
plt.savefig("figures/v2_lqc_efolds_transfer_map.png", dpi=200)
print("✅ График сохранён: figures/v2_lqc_efolds_transfer_map.pdf")
