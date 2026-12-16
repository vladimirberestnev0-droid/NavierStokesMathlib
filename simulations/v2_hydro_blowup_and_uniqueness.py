import numpy as np
import matplotlib.pyplot as plt
from pathlib import Path

Path("simulations").mkdir(exist_ok=True)
Path("figures").mkdir(exist_ok=True)

def make_grid(N):
    L = 2 * np.pi
    x = np.linspace(0, L, N, endpoint=False)
    X, Y, Z = np.meshgrid(x, x, x, indexing='ij')
    k1d = np.fft.fftfreq(N, d=1.0 / N)
    KX, KY, KZ = np.meshgrid(k1d, k1d, k1d, indexing='ij')
    K2 = KX**2 + KY**2 + KZ**2
    K2_safe = np.where(K2 == 0, 1.0, K2)
    kmax = N // 3
    dealias = (np.abs(KX) <= kmax) & (np.abs(KY) <= kmax) & (np.abs(KZ) <= kmax)
    return X, Y, Z, KX, KY, KZ, K2, K2_safe, dealias

def initial_collapsing_vortex_pair(X, Y, Z):
    # Антипараллельные возмущённые вихревые трубки с сильным локальным растяжением
    # (модельный сценарий коллапса Кроу / Бакмастера — Алпёге)
    r1_sq = (X - np.pi + 0.35 * np.cos(Z))**2 + (Y - np.pi)**2
    r2_sq = (X - np.pi - 0.35 * np.cos(Z))**2 + (Y - np.pi)**2
    sig = 0.42
    wz = 18.0 * (np.exp(-r1_sq / sig**2) - np.exp(-r2_sq / sig**2))
    wx = 4.5 * np.sin(Z) * np.exp(-((X - np.pi)**2 + (Y - np.pi)**2) / (1.5 * sig**2))
    wy = 4.5 * np.cos(Z) * np.exp(-((X - np.pi)**2 + (Y - np.pi)**2) / (1.5 * sig**2))
    return wx, wy, wz

def run_3d_dns(N=48, nu=8e-4, kappa=0.01, mode="log_beta2", t_max=0.28, dt=0.0005):
    X, Y, Z, KX, KY, KZ, K2, K2_safe, dealias = make_grid(N)
    wx, wy, wz = initial_collapsing_vortex_pair(X, Y, Z)

    # Проекция на соленоидальное поле div(w) = 0
    whx, why, whz = np.fft.fftn(wx), np.fft.fftn(wy), np.fft.fftn(wz)
    div_h = (KX * whx + KY * why + KZ * whz) / K2_safe
    whx -= KX * div_h
    why -= KY * div_h
    whz -= KZ * div_h
    whx *= dealias
    why *= dealias
    whz *= dealias

    omega0 = 10.0
    steps = int(t_max / dt)
    times, max_w, enstrophy = [], [], []

    def rhs(wx_h, wy_h, wz_h):
        # Скорость из закона Био — Савара: u_hat = i (k x w_hat) / k^2
        ux_h = 1j * (KY * wz_h - KZ * wy_h) / K2_safe
        uy_h = 1j * (KZ * wx_h - KX * wz_h) / K2_safe
        uz_h = 1j * (KX * wy_h - KY * wx_h) / K2_safe

        ux, uy, uz = np.fft.ifftn(ux_h).real, np.fft.ifftn(uy_h).real, np.fft.ifftn(uz_h).real
        wx, wy, wz = np.fft.ifftn(wx_h).real, np.fft.ifftn(wy_h).real, np.fft.ifftn(wz_h).real
        w_sq = wx**2 + wy**2 + wz**2

        # Нелинейный конвективный и вихрерастягивающий член curl(u x w)
        cx = uy * wz - uz * wy
        cy = uz * wx - ux * wz
        cz = ux * wy - uy * wx
        cxh, cyh, czh = np.fft.fftn(cx), np.fft.fftn(cy), np.fft.fftn(cz)
        nlx = 1j * (KY * czh - KZ * cyh)
        nly = 1j * (KZ * cxh - KX * czh)
        nlz = 1j * (KX * cyh - KY * cxh)

        # Конформный фактор усиления вязкости в зависимости от показателя beta
        x_norm = w_sq / (omega0**2)
        if mode == "classical" or kappa == 0.0:
            phi2 = 1.0
        elif mode == "beta0_weak":
            phi2 = 1.0 + kappa * 25.0 * np.log(1.0 + x_norm)
        elif mode == "log_beta2":
            phi2 = 1.0 + kappa * w_sq * np.log(1.0 + x_norm)
        elif mode == "smag_beta4":
            phi2 = 1.0 + kappa * w_sq * (1.0 + x_norm)

        # Главная дивергентная часть оператора конформной диффузии div(nu * phi2 * grad w)
        def diff_comp(wh):
            gx = np.fft.ifftn(1j * KX * wh).real
            gy = np.fft.ifftn(1j * KY * wh).real
            gz = np.fft.ifftn(1j * KZ * wh).real
            return nu * (
                1j * KX * np.fft.fftn(phi2 * gx) +
                1j * KY * np.fft.fftn(phi2 * gy) +
                1j * KZ * np.fft.fftn(phi2 * gz)
            )

        rx = (nlx + diff_comp(wx_h)) * dealias
        ry = (nly + diff_comp(wy_h)) * dealias
        rz = (nlz + diff_comp(wz_h)) * dealias
        return rx, ry, rz

    for s in range(steps):
        wx_r, wy_r, wz_r = np.fft.ifftn(whx).real, np.fft.ifftn(why).real, np.fft.ifftn(whz).real
        w2 = wx_r**2 + wy_r**2 + wz_r**2
        times.append(s * dt)
        max_w.append(np.sqrt(np.max(w2)))
        enstrophy.append(0.5 * np.mean(w2) * (2 * np.pi)**3)

        # Схема Хойна (RK2) с запасом устойчивости (dt = 0.0005)
        k1x, k1y, k1z = rhs(whx, why, whz)
        k2x, k2y, k2z = rhs(whx + dt * k1x, why + dt * k1y, whz + dt * k1z)
        whx += 0.5 * dt * (k1x + k2x)
        why += 0.5 * dt * (k1y + k2y)
        whz += 0.5 * dt * (k1z + k2z)

        # Поддержание соленоидальности от накопления ошибок округления
        div_h = (KX * whx + KY * why + KZ * whz) / K2_safe
        whx -= KX * div_h
        why -= KY * div_h
        whz -= KZ * div_h

    # Изотропный энергетический спектр E(k) и финальное поле скорости u
    ux_h = 1j * (KY * whz - KZ * why) / K2_safe
    uy_h = 1j * (KZ * whx - KX * whz) / K2_safe
    uz_h = 1j * (KX * why - KY * whx) / K2_safe
    u_phys = (np.fft.ifftn(ux_h).real, np.fft.ifftn(uy_h).real, np.fft.ifftn(uz_h).real)

    ek_3d = 0.5 * (np.abs(ux_h)**2 + np.abs(uy_h)**2 + np.abs(uz_h)**2) / (N**6)
    kmag = np.sqrt(K2)
    kbins = np.arange(1, N // 3)
    spec = np.array([np.sum(ek_3d[(kmag >= k - 0.5) & (kmag < k + 0.5)]) for k in kbins])
    return np.array(times), np.array(max_w), np.array(enstrophy), kbins, spec, u_phys

print("Запуск 3D DNS экспериментов (N=48, dt=0.0005, t_max=0.28)...")
t_cl, w_cl, e_cl, kb, sp_cl, _ = run_3d_dns(kappa=0.0, mode="classical")
t_b0, w_b0, e_b0, _, sp_b0, _ = run_3d_dns(kappa=0.004, mode="beta0_weak")
t_b2, w_b2, e_b2, _, sp_b2, _ = run_3d_dns(kappa=0.004, mode="log_beta2")
t_b4, w_b4, e_b4, _, sp_b4, _ = run_3d_dns(kappa=0.004, mode="smag_beta4")

# Эксперимент 2: сходимость траекторий при kappa -> 0+ за моментом пика T*
kappas_seq = [0.012, 0.006, 0.003, 0.0015, 0.00075]
u_trajs = [run_3d_dns(kappa=kp, mode="log_beta2")[5] for kp in kappas_seq]
l2_diffs = []
for i in range(len(kappas_seq) - 1):
    du2 = sum(np.mean((u_trajs[i][c] - u_trajs[i + 1][c])**2) for c in range(3))
    l2_diffs.append(np.sqrt(du2))

print(f"Пик |ω|: Классика={w_cl.max():.2f}, β=0={w_b0.max():.2f}, β=2,δ=1 (наша)={w_b2.max():.2f}, β=4={w_b4.max():.2f}")
print(f"L2-разности траекторий при κ -> 0+: {[round(d, 5) for d in l2_diffs]}")

fig, axes = plt.subplots(1, 3, figsize=(15, 4.5))

# Панель 1: Подавление пика завихрённости в сценарии коллапса
axes[0].plot(t_cl, w_cl, 'k--', lw=2, label=r'Классика ($\kappa=0$)')
axes[0].plot(t_b0, w_b0, 'orange', lw=1.8, label=r'Слабый лог ($\beta=0$)')
axes[0].plot(t_b2, w_b2, 'crimson', lw=2.4, label=r'Конформно-планковская ($\beta=2, \delta=1$)')
axes[0].plot(t_b4, w_b4, 'royalblue', lw=1.8, ls='-.', label=r'Смагоринский ($\beta=4$)')
axes[0].set_title(r'1. Подавление роста $\|\omega\|_{L^\infty}(t)$')
axes[0].set_xlabel('Время t')
axes[0].set_ylabel(r'$\|\omega(t)\|_{L^\infty}$')
axes[0].grid(True, alpha=0.3)
axes[0].legend(fontsize=8.5)

# Панель 2: Сходимость траекторий при kappa -> 0+ за T*
axes[1].loglog(kappas_seq[:-1], l2_diffs, 'o-', color='darkgreen', lw=2, markersize=7)
axes[1].set_title(r'2. Сходимость $\|u_{\kappa_i} - u_{\kappa_{i+1}}\|_{L^2}$ при $t > T^*$')
axes[1].set_xlabel(r'Параметр регуляризации $\kappa$')
axes[1].set_ylabel(r'$\|u_{\kappa_i} - u_{\kappa_{i+1}}\|_{L^2}$')
axes[1].grid(True, which='both', alpha=0.3)

# Панель 3: Минимальное искажение спектра энергии E(k)
axes[2].loglog(kb, sp_cl + 1e-12, 'k--', lw=2, label=r'Классика ($\kappa=0$)')
axes[2].loglog(kb, sp_b2 + 1e-12, 'crimson', lw=2.4, label=r'Наша модель ($\beta=2, \delta=1$)')
axes[2].loglog(kb, sp_b4 + 1e-12, 'royalblue', lw=1.8, ls='-.', label=r'Смагоринский ($\beta=4$)')
axes[2].set_title('3. Спектр энергии $E(k)$ (минимальное искажение)')
axes[2].set_xlabel('Волновое число k')
axes[2].set_ylabel('E(k)')
axes[2].grid(True, which='both', alpha=0.3)
axes[2].legend(fontsize=8.5)

plt.tight_layout()
plt.savefig("figures/v2_blowup_uniqueness_exponents.pdf", dpi=300)
plt.savefig("figures/v2_blowup_uniqueness_exponents.png", dpi=200)
print("✅ График сохранён: figures/v2_blowup_uniqueness_exponents.pdf")
