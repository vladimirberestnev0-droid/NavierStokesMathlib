import os
import time
import numpy as np
import scipy.fft as sfft
import matplotlib.pyplot as plt


def run_unified_3d_dns(N=64, nu=3e-4, t_max=0.85):
    print("=" * 94)
    print(f"ЭТАЛОННЫЙ 3D ПСЕВДОСПЕКТРАЛЬНЫЙ DNS (SCIPY RFFT BATCH, РЕШЁТКА {N}^3, nu={nu})")
    print("=" * 94)

    L = 2.0 * np.pi
    vol = L**3
    x = np.linspace(0.0, L, N, endpoint=False)
    X, Y, Z = np.meshgrid(x, x, x, indexing="ij")

    k_xy = sfft.fftfreq(N, d=1.0 / N)
    k_z = sfft.rfftfreq(N, d=1.0 / N)
    KX, KY, KZ = np.meshgrid(k_xy, k_xy, k_z, indexing="ij")
    K_vec = np.array([KX, KY, KZ])
    K2 = KX**2 + KY**2 + KZ**2
    K2_safe = np.where(K2 == 0.0, 1.0, K2)

    k_cut = N / 3.0
    k_max_sq = 3.0 * (k_cut**2)
    dealias = ((np.abs(KX) < k_cut) & (np.abs(KY) < k_cut) & (np.abs(KZ) < k_cut)).astype(np.float64)

    # Веса для точного расчёта 3D-спектра E(k) в полупространстве rfftn
    weights = np.full_like(K2, 2.0)
    weights[:, :, 0] = 1.0
    if N % 2 == 0:
        weights[:, :, -1] = 1.0

    def rfft3(field):
        return sfft.rfftn(field, axes=(-3, -2, -1), workers=-1)

    def irfft3(field_hat):
        return sfft.irfftn(field_hat, s=(N, N, N), axes=(-3, -2, -1), workers=-1)

    def curl_hat(u_hat):
        return np.array([
            1j * (KY * u_hat[2] - KZ * u_hat[1]),
            1j * (KZ * u_hat[0] - KX * u_hat[2]),
            1j * (KX * u_hat[1] - KY * u_hat[0]),
        ])

    def leray_project(f_hat):
        k_dot_f = KX * f_hat[0] + KY * f_hat[1] + KZ * f_hat[2]
        p_hat = k_dot_f / K2_safe
        p_hat[0, 0, 0] = 0.0
        return (f_hat - K_vec * p_hat) * dealias

    # Точные начальные данные из Раздела 6: сталкивающиеся антипараллельные вихревые трубки
    def init_antiparallel_vortex_tubes():
        y1 = np.pi - 0.45 + 0.16 * np.cos(X)
        y2 = np.pi + 0.45 - 0.16 * np.cos(X)
        z0 = np.pi
        r1_sq = (Y - y1) ** 2 + (Z - z0) ** 2
        r2_sq = (Y - y2) ** 2 + (Z - z0) ** 2
        sigma = 0.28
        Gamma = 24.0
        e1 = np.exp(-r1_sq / sigma**2)
        e2 = np.exp(-r2_sq / sigma**2)
        wx = Gamma * (e1 - e2)
        wy = -0.16 * np.sin(X) * Gamma * (e1 + e2)
        wz = np.zeros_like(wx)
        w_hat = rfft3(np.array([wx, wy, wz])) * dealias
        u_hat = curl_hat(w_hat) / K2_safe
        u_hat[:, 0, 0, 0] = 0.0
        return leray_project(u_hat)

    u_hat_init = init_antiparallel_vortex_tubes()
    omega_init = irfft3(curl_hat(u_hat_init))
    om_sq_init = np.sum(omega_init**2, axis=0)
    omega0_sq = float(np.mean(om_sq_init))
    E0_init = 0.5 * omega0_sq * vol
    print(f"Начальная энстрофия E(0) = {E0_init:.2f}, пик |ω(0)|^2 = {np.max(om_sq_init):.2f}, ω0^2 = {omega0_sq:.2f}")

    def compute_phi_sq(om_sq, kappa, mode):
        if mode == "classical" or kappa == 0.0:
            return 1.0
        x_norm = om_sq / omega0_sq
        if mode == "beta0_weak":
            return 1.0 + kappa * omega0_sq * np.log1p(x_norm)
        elif mode == "log_beta2":
            return 1.0 + kappa * om_sq * np.log1p(x_norm)
        elif mode == "smag_beta4":
            return 1.0 + kappa * om_sq * (1.0 + x_norm)
        raise ValueError(f"Неизвестный режим: {mode}")

    def compute_rhs(u_hat, kappa, mode):
        u = irfft3(u_hat)
        w_hat = curl_hat(u_hat)
        omega = irfft3(w_hat)

        cross = np.array([
            u[1] * omega[2] - u[2] * omega[1],
            u[2] * omega[0] - u[0] * omega[2],
            u[0] * omega[1] - u[1] * omega[0],
        ])
        rhs_hat = rfft3(cross)

        u_max = float(np.max(np.abs(u)))
        if kappa > 0.0 and mode != "classical":
            om_sq = omega[0]**2 + omega[1]**2 + omega[2]**2
            phi_sq = compute_phi_sq(om_sq, kappa, mode)
            phi_max = float(np.max(phi_sq))

            grad_u_hat = 1j * K_vec[:, None] * u_hat[None, :]
            grad_u = irfft3(grad_u_hat)

            # Полный симметричный тензор напряжений Π_ij = 2 ν φ² S_ij
            S00 = 2.0 * nu * phi_sq * grad_u[0, 0]
            S11 = 2.0 * nu * phi_sq * grad_u[1, 1]
            S22 = 2.0 * nu * phi_sq * grad_u[2, 2]
            S01 = nu * phi_sq * (grad_u[0, 1] + grad_u[1, 0])
            S02 = nu * phi_sq * (grad_u[0, 2] + grad_u[2, 0])
            S12 = nu * phi_sq * (grad_u[1, 2] + grad_u[2, 1])

            tau_hat = rfft3(np.array([S00, S11, S22, S01, S02, S12]))
            rhs_hat[0] += 1j * (KX * tau_hat[0] + KY * tau_hat[3] + KZ * tau_hat[4])
            rhs_hat[1] += 1j * (KX * tau_hat[3] + KY * tau_hat[1] + KZ * tau_hat[5])
            rhs_hat[2] += 1j * (KX * tau_hat[4] + KY * tau_hat[5] + KZ * tau_hat[2])
        else:
            phi_max = 1.0
            rhs_hat -= nu * K2 * u_hat

        return leray_project(rhs_hat), u_max, phi_max

    def integrate_case(kappa, mode, record_series=True):
        t0_wall = time.time()
        u_hat = u_hat_init.copy()
        t_cur = 0.0
        step = 0
        t_arr, enst_arr, wmax_arr = [], [], []

        while t_cur < t_max - 1e-12:
            k1, u_max, phi_max = compute_rhs(u_hat, kappa, mode)

            if record_series and step % 4 == 0:
                omega = irfft3(curl_hat(u_hat))
                om_sq = omega[0]**2 + omega[1]**2 + omega[2]**2
                t_arr.append(t_cur)
                enst_arr.append(0.5 * float(np.mean(om_sq)) * vol)
                wmax_arr.append(float(np.sqrt(np.max(om_sq))))

            dt_adv = 0.45 / max(u_max * k_cut, 1e-8)
            dt_diff = 0.65 / max(nu * phi_max * k_max_sq, 1e-8)
            dt = min(dt_adv, dt_diff, 0.005, t_max - t_cur)

            k2, _, _ = compute_rhs(u_hat + 0.5 * dt * k1, kappa, mode)
            k3, _, _ = compute_rhs(u_hat + 0.5 * dt * k2, kappa, mode)
            k4, _, _ = compute_rhs(u_hat + dt * k3, kappa, mode)
            u_hat = u_hat + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)

            t_cur += dt
            step += 1

        omega = irfft3(curl_hat(u_hat))
        om_sq = omega[0]**2 + omega[1]**2 + omega[2]**2
        if record_series:
            t_arr.append(t_cur)
            enst_arr.append(0.5 * float(np.mean(om_sq)) * vol)
            wmax_arr.append(float(np.sqrt(np.max(om_sq))))

        # Финальное поле скорости u(t_max) и изотропный спектр E(k)
        u_final = irfft3(u_hat)
        ek_3d = 0.5 * weights * np.sum(np.abs(u_hat)**2, axis=0) / (N**6)
        kmag = np.sqrt(K2)
        kbins = np.arange(1, int(k_cut))
        spec = np.array([np.sum(ek_3d[(kmag >= k - 0.5) & (kmag < k + 0.5)]) for k in kbins])

        elapsed = time.time() - t0_wall
        return {
            "t": np.array(t_arr),
            "enst": np.array(enst_arr),
            "wmax": np.array(wmax_arr),
            "kbins": kbins,
            "spec": spec,
            "u_final": u_final,
            "steps": step,
            "elapsed": elapsed,
        }

    # --- ЭКСПЕРИМЕНТ 1: Сравнение показателей УФ-пополнения (κ = 0.004) ---
    print("\n1. Сравнение моделей УФ-диссипации при κ = 0.004:")
    models = [
        ("classical", 0.0, "Классика (κ = 0)"),
        ("beta0_weak", 0.004, "Слабый лог (β = 0)"),
        ("log_beta2", 0.004, "Конформно-планковская (β = 2, δ = 1)"),
        ("smag_beta4", 0.004, "Смагоринский (β = 4)"),
    ]
    res_models = {}
    for mode_key, kap_val, label in models:
        r = integrate_case(kap_val, mode_key, record_series=True)
        res_models[mode_key] = r
        print(
            f"   {label:<38} | шагов={r['steps']:<4d} | "
            f"max E(t)={np.max(r['enst']):7.2f} | max |ω|_∞={np.max(r['wmax']):6.2f} ({r['elapsed']:.1f}s)"
        )

    # --- ЭКСПЕРИМЕНТ 2: L2-сходимость траекторий при κ -> 0+ за моментом пика ---
    print("\n2. Проверка L2-сходимости траекторий при κ -> 0+ в момент t = 0.85:")
    kappas_seq = [0.008, 0.004, 0.002, 0.001, 0.0005]
    u_trajs = []
    for kp in kappas_seq:
        if kp == 0.004:
            r = res_models["log_beta2"]  # переиспользуем уже посчитанный прогон
        else:
            r = integrate_case(kp, "log_beta2", record_series=False)
            print(f"   kappa = {kp:<7.4f} | шагов={r['steps']:<4d} ({r['elapsed']:.1f}s)")
        u_trajs.append(r["u_final"])

    l2_diffs = []
    for i in range(len(kappas_seq) - 1):
        du2 = float(np.mean(np.sum((u_trajs[i] - u_trajs[i + 1])**2, axis=0)))
        l2_diffs.append(np.sqrt(du2))
    print(f"   L2-разности ||u_{{κ_i}} - u_{{κ_{{i+1}}}}||_L2: {[round(d, 5) for d in l2_diffs]}")

    # --- ВИЗУАЛИЗАЦИЯ ---
    os.makedirs("figures", exist_ok=True)
    fig, axes = plt.subplots(1, 3, figsize=(15.5, 4.6), dpi=150)

    # Панель 1: Подавление пика завихрённости
    axes[0].plot(res_models["classical"]["t"], res_models["classical"]["wmax"], "k--", lw=2.0, label=r"Классика ($\kappa=0$)")
    axes[0].plot(res_models["beta0_weak"]["t"], res_models["beta0_weak"]["wmax"], "darkorange", lw=1.8, label=r"Слабый лог ($\beta=0$)")
    axes[0].plot(res_models["log_beta2"]["t"], res_models["log_beta2"]["wmax"], "crimson", lw=2.4, label=r"Конформно-планковская ($\beta=2, \delta=1$)")
    axes[0].plot(res_models["smag_beta4"]["t"], res_models["smag_beta4"]["wmax"], "royalblue", lw=1.8, ls="-.", label=r"Смагоринский ($\beta=4$)")
    axes[0].set_title(r"1. Подавление роста $\|\omega(t)\|_{L^\infty}$")
    axes[0].set_xlabel("Время $t$")
    axes[0].set_ylabel(r"$\|\omega(t)\|_{L^\infty}$")
    axes[0].grid(True, alpha=0.25)
    axes[0].legend(fontsize=8)

    # Панель 2: Сходимость траекторий при kappa -> 0+
    axes[1].loglog(kappas_seq[:-1], l2_diffs, "o-", color="darkgreen", lw=2.2, markersize=7,
                   label=r"$\|u_{\kappa_i} - u_{\kappa_{i+1}}\|_{L^2}$")
    axes[1].set_title(r"2. Сходимость траекторий при $\kappa \to 0^+$ ($t > T^*$)")
    axes[1].set_xlabel(r"Параметр регуляризации $\kappa$")
    axes[1].set_ylabel(r"$L^2$-разность скорости")
    axes[1].grid(True, which="both", alpha=0.25)
    axes[1].legend(fontsize=8.5)
       # Панель 3: Спектр энергии E(k)
    kb = res_models["classical"]["kbins"]
    axes[2].loglog(kb, res_models["classical"]["spec"] + 1e-14, "k--", lw=2.0, label=r"Классика ($\kappa=0$)")
    axes[2].loglog(kb, res_models["log_beta2"]["spec"] + 1e-14, "crimson", lw=2.4, label=r"Наша модель ($\beta=2, \delta=1$)")
    axes[2].loglog(kb, res_models["smag_beta4"]["spec"] + 1e-14, "royalblue", lw=1.8, ls="-.", label=r"Смагоринский ($\beta=4$)")
    axes[2].set_title("3. Спектр энергии $E(k)$ (минимальное искажение)")
    axes[2].set_xlabel("Волновое число $k$")
    axes[2].set_ylabel("$E(k)$")
    axes[2].grid(True, which="both", alpha=0.25)
    axes[2].legend(fontsize=8)

    plt.tight_layout()
    plt.savefig("figures/v2_blowup_uniqueness_exponents.pdf", dpi=300)
    plt.savefig("figures/v2_blowup_uniqueness_exponents.png", dpi=200)
    print("=" * 94)
    print("✅ Графики сохранены: figures/v2_blowup_uniqueness_exponents.pdf и .png")


if __name__ == "__main__":
    run_unified_3d_dns()
