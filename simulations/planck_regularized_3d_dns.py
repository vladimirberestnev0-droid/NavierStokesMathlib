import os
import time
import numpy as np
import matplotlib.pyplot as plt


def run_3d_collapse_dns(N=64, nu=3e-4, t_max=0.85):
    print("=" * 92)
    print(f"БЫСТРЫЙ 3D ПСЕВДОСПЕКТРАЛЬНЫЙ DNS (RFFT BATCH, РЕШЁТКА {N}^3, nu={nu})")
    print("=" * 92)

    L = 2.0 * np.pi
    vol = L**3
    x = np.linspace(0.0, L, N, endpoint=False)
    X, Y, Z = np.meshgrid(x, x, x, indexing="ij")

    # Волновые числа для вещественного 3D БПФ (rfftn по осям (0, 1, 2))
    k_xy = np.fft.fftfreq(N, d=1.0 / N)
    k_z = np.fft.rfftfreq(N, d=1.0 / N)
    KX, KY, KZ = np.meshgrid(k_xy, k_xy, k_z, indexing="ij")
    K_vec = np.array([KX, KY, KZ])
    K2 = KX**2 + KY**2 + KZ**2
    K2_safe = np.where(K2 == 0.0, 1.0, K2)

    # Маска деалиасинга 2/3 Орзага
    k_cut = N / 3.0
    k_max_sq = 3.0 * (k_cut**2)
    dealias = ((np.abs(KX) < k_cut) & (np.abs(KY) < k_cut) & (np.abs(KZ) < k_cut)).astype(np.float64)

    def rfft3(field):
        return np.fft.rfftn(field, axes=(-3, -2, -1))

    def irfft3(field_hat):
        return np.fft.irfftn(field_hat, s=(N, N, N), axes=(-3, -2, -1))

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

    # Начальные данные: сильные сталкивающиеся антипараллельные вихревые трубки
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
    print(f"Начальная энстрофия E(0) = {E0_init:.2f}, пик |ω(0)|^2 = {np.max(om_sq_init):.2f}")

    def compute_rhs(u_hat, kappa):
        u = irfft3(u_hat)
        w_hat = curl_hat(u_hat)
        omega = irfft3(w_hat)

        # Ротационная форма конвекции u × ω (один батчевый rfft3)
        cross = np.array([
            u[1] * omega[2] - u[2] * omega[1],
            u[2] * omega[0] - u[0] * omega[2],
            u[0] * omega[1] - u[1] * omega[0],
        ])
        rhs_hat = rfft3(cross)

        u_max = float(np.max(np.abs(u)))
        if kappa > 0.0:
            om_sq = omega[0]**2 + omega[1]**2 + omega[2]**2
            phi_sq = 1.0 + kappa * om_sq * np.log1p(om_sq / omega0_sq)
            phi_max = float(np.max(phi_sq))

            # Вычисляем 9 компонент градиента скорости одним батчевым irfft3
            grad_u_hat = 1j * K_vec[:, None] * u_hat[None, :]
            grad_u = irfft3(grad_u_hat)

            # 6 независимых компонент симметричного тензора Π_ij = 2 ν φ² S_ij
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

    kappas = [0.0, 0.0005, 0.002, 0.006]
    results = {}

    for kap in kappas:
        t0_wall = time.time()
        u_hat = u_hat_init.copy()
        t_cur = 0.0
        step = 0
        t_arr, enst_arr, wmax_arr, mu_core_arr = [], [], [], []

        while t_cur < t_max - 1e-12:
            k1, u_max, phi_max = compute_rhs(u_hat, kap)

            if step % 4 == 0:
                omega = irfft3(curl_hat(u_hat))
                om_sq = omega[0]**2 + omega[1]**2 + omega[2]**2
                enst = 0.5 * float(np.mean(om_sq)) * vol
                wmax = float(np.sqrt(np.max(om_sq)))
                thresh = 1.0 / (kap if kap > 0.0 else 0.002)
                mu_core = float(np.mean(om_sq >= thresh))
                t_arr.append(t_cur)
                enst_arr.append(enst)
                wmax_arr.append(wmax)
                mu_core_arr.append(mu_core)

            dt_adv = 0.45 / max(u_max * k_cut, 1e-8)
            dt_diff = 0.65 / max(nu * phi_max * k_max_sq, 1e-8)
            dt = min(dt_adv, dt_diff, 0.005, t_max - t_cur)

            k2, _, _ = compute_rhs(u_hat + 0.5 * dt * k1, kap)
            k3, _, _ = compute_rhs(u_hat + 0.5 * dt * k2, kap)
            k4, _, _ = compute_rhs(u_hat + dt * k3, kap)
            u_hat = u_hat + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)

            t_cur += dt
            step += 1

        omega = irfft3(curl_hat(u_hat))
        om_sq = omega[0]**2 + omega[1]**2 + omega[2]**2
        t_arr.append(t_cur)
        enst_arr.append(0.5 * float(np.mean(om_sq)) * vol)
        wmax_arr.append(float(np.sqrt(np.max(om_sq))))
        thresh = 1.0 / (kap if kap > 0.0 else 0.002)
        mu_core_arr.append(float(np.mean(om_sq >= thresh)))

        results[kap] = {
            "t": np.array(t_arr),
            "enst": np.array(enst_arr),
            "wmax": np.array(wmax_arr),
            "mu_core": np.array(mu_core_arr),
        }
        print(f"   kappa = {kap:<7.4f} | шагов = {step:<4d} | max E(t) = {np.max(enst_arr):8.2f} | "
              f"max |ω|_∞ = {np.max(wmax_arr):7.2f} | max μ(Ω_core) = {np.max(mu_core_arr):.5f} "
              f"({time.time() - t0_wall:.1f}s)")

    os.makedirs("figures", exist_ok=True)
    fig, axes = plt.subplots(1, 3, figsize=(15, 4.5), dpi=150)
    colors = {0.0: "crimson", 0.0005: "darkorange", 0.002: "teal", 0.006: "navy"}
    labels = {
        0.0: "Классика ($\\kappa = 0$)",
        0.0005: "Планк ($\\kappa = 0.0005$)",
        0.002: "Планк ($\\kappa = 0.002$)",
        0.006: "Планк ($\\kappa = 0.006$)",
    }

    for kap in kappas:
        r = results[kap]
        ls = "--" if kap == 0.0 else "-"
        axes[0].plot(r["t"], r["enst"], color=colors[kap], ls=ls, lw=2.0, label=labels[kap])
        axes[1].plot(r["t"], r["wmax"], color=colors[kap], ls=ls, lw=2.0, label=labels[kap])

    axes[0].set_title("(a) Подавление роста энстрофии $E(t)$")
    axes[0].set_xlabel("Время $t$")
    axes[0].set_ylabel("Энстрофия $E(t)$")
    axes[0].legend(fontsize=8)
    axes[0].grid(True, alpha=0.25)

    axes[1].set_title("(b) Насыщение пика завихрённости $\\|\\omega\\|_{L^\\infty}$")
    axes[1].set_xlabel("Время $t$")
    axes[1].set_ylabel("Максимум завихрённости $\\|\\omega(t)\\|_{L^\\infty}$")
    axes[1].legend(fontsize=8)
    axes[1].grid(True, alpha=0.25)

    kap_pos = np.array([0.0005, 0.002, 0.006])
    mu_peaks = np.array([np.max(results[k]["mu_core"]) for k in kap_pos])
    kap_grid = np.linspace(0.0, 0.0065, 100)
    E_ref = float(np.max(results[0.0005]["enst"]))
    chebyshev_bound = (2.0 * E_ref * kap_grid) / vol

    axes[2].plot(kap_pos, mu_peaks, "o-", color="darkgreen", lw=2.2, markersize=7,
                 label="3D DNS: $\\max_t \\mu(\\Omega_{\\mathrm{core}}) / (2\\pi)^3$")
    axes[2].plot(kap_grid, chebyshev_bound, "--", color="dimgray", lw=1.6,
                 label="Граница Чебышёва: $2 E_{\\max} \\kappa / (2\\pi)^3$")
    axes[2].set_title("(c) Стягивание ядра коллапса при $\\kappa \\to 0^+$")
    axes[2].set_xlabel("Планковский параметр $\\kappa = \\alpha t_P^2$")
    axes[2].set_ylabel("Доля объёма ядра $\\mu(\\Omega_{\\mathrm{core}}) / (2\\pi)^3$")
    axes[2].legend(fontsize=8)
    axes[2].grid(True, alpha=0.25)

    plt.tight_layout()
    plt.savefig("figures/planck_regularized_3d_dns.png", dpi=300)
    plt.savefig("figures/planck_regularized_3d_dns.pdf")
    print("=" * 92)
    print("Графики 3D DNS сохранены: figures/planck_regularized_3d_dns.png и .pdf")


if __name__ == "__main__":
    run_3d_collapse_dns()
