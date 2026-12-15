import os
import time
import numpy as np
import matplotlib.pyplot as plt


def run_3d_collapse_dns(N=64, nu=2.5e-4, t_max=0.65):
    print("=" * 92)
    print(f"ПРЯМОЙ 3D ПСЕВДОСПЕКТРАЛЬНЫЙ DNS НА ГРАНИ КОЛЛАПСА (РЕШЁТКА {N}^3, nu={nu})")
    print("=" * 92)

    L = 2.0 * np.pi
    vol = L**3
    x = np.linspace(0.0, L, N, endpoint=False)
    X, Y, Z = np.meshgrid(x, x, x, indexing="ij")

    k1d = np.fft.fftfreq(N, d=1.0 / N)
    KX, KY, KZ = np.meshgrid(k1d, k1d, k1d, indexing="ij")
    K_vec = (KX, KY, KZ)
    K2 = KX**2 + KY**2 + KZ**2
    K2_safe = np.where(K2 == 0.0, 1.0, K2)

    # Маска деалиасинга 2/3 Орзага
    k_cut = N / 3.0
    k_max_sq = 3.0 * (k_cut**2)
    dealias = ((np.abs(KX) < k_cut) & (np.abs(KY) < k_cut) & (np.abs(KZ) < k_cut)).astype(np.float64)

    def curl_from_u_hat(u_hat):
        wx_hat = 1j * (KY * u_hat[2] - KZ * u_hat[1])
        wy_hat = 1j * (KZ * u_hat[0] - KX * u_hat[2])
        wz_hat = 1j * (KX * u_hat[1] - KY * u_hat[0])
        return np.array([
            np.fft.ifftn(wx_hat).real,
            np.fft.ifftn(wy_hat).real,
            np.fft.ifftn(wz_hat).real,
        ])

    def leray_project(f_hat):
        k_dot_f = KX * f_hat[0] + KY * f_hat[1] + KZ * f_hat[2]
        p_hat = k_dot_f / K2_safe
        p_hat[0, 0, 0] = 0.0
        return np.array([
            (f_hat[0] - KX * p_hat) * dealias,
            (f_hat[1] - KY * p_hat) * dealias,
            (f_hat[2] - KZ * p_hat) * dealias,
        ])

    # Начальные данные: сильные антипараллельные возмущённые вихревые трубки
    def init_antiparallel_vortex_tubes():
        y1 = np.pi - 0.50 + 0.14 * np.cos(X)
        y2 = np.pi + 0.50 - 0.14 * np.cos(X)
        z0 = np.pi
        r1_sq = (Y - y1) ** 2 + (Z - z0) ** 2
        r2_sq = (Y - y2) ** 2 + (Z - z0) ** 2
        sigma = 0.30
        Gamma = 12.0
        e1 = np.exp(-r1_sq / sigma**2)
        e2 = np.exp(-r2_sq / sigma**2)
        wx = Gamma * (e1 - e2)
        wy = -0.14 * np.sin(X) * Gamma * (e1 + e2)
        wz = np.zeros_like(wx)
        w_hat = np.array([np.fft.fftn(wx), np.fft.fftn(wy), np.fft.fftn(wz)]) * dealias
        ux_hat = 1j * (KY * w_hat[2] - KZ * w_hat[1]) / K2_safe
        uy_hat = 1j * (KZ * w_hat[0] - KX * w_hat[2]) / K2_safe
        uz_hat = 1j * (KX * w_hat[1] - KY * w_hat[0]) / K2_safe
        u_hat = np.array([ux_hat, uy_hat, uz_hat]) * dealias
        u_hat[:, 0, 0, 0] = 0.0
        return leray_project(u_hat)

    u_hat_init = init_antiparallel_vortex_tubes()
    omega_init = curl_from_u_hat(u_hat_init)
    om_sq_init = np.sum(omega_init**2, axis=0)
    omega0_sq = float(np.mean(om_sq_init))
    E0_init = 0.5 * omega0_sq * vol
    print(f"Начальная энстрофия E(0) = {E0_init:.2f}, пик |ω(0)|^2 = {np.max(om_sq_init):.2f}")

    def compute_rhs_and_max_rates(u_hat, kappa):
        u = np.array([np.fft.ifftn(u_hat[i]).real for i in range(3)])
        omega = curl_from_u_hat(u_hat)

        # Ротационная форма нелинейности: u × ω
        cross = np.array([
            u[1] * omega[2] - u[2] * omega[1],
            u[2] * omega[0] - u[0] * omega[2],
            u[0] * omega[1] - u[1] * omega[0],
        ])
        rhs_hat = np.array([np.fft.fftn(cross[i]) for i in range(3)])

        u_max = float(np.max(np.sqrt(u[0]**2 + u[1]**2 + u[2]**2)))

        if kappa > 0.0:
            om_sq = omega[0]**2 + omega[1]**2 + omega[2]**2
            phi_sq = 1.0 + kappa * om_sq * np.log1p(om_sq / omega0_sq)
            phi_max = float(np.max(phi_sq))

            # Вычисляем 9 компонент ∇u один раз
            grad_u = np.empty((3, 3, N, N, N), dtype=np.float64)
            for i in range(3):
                for j in range(3):
                    grad_u[i, j] = np.fft.ifftn(1j * K_vec[i] * u_hat[j]).real

            # Симметричный тензор напряжений Π_ij = 2 ν φ²(|ω|) S_ij(u)
            for i in range(3):
                for j in range(i, 3):
                    tau_ij = nu * phi_sq * (grad_u[i, j] + grad_u[j, i])
                    tau_hat = np.fft.fftn(tau_ij)
                    rhs_hat[j] += 1j * K_vec[i] * tau_hat
                    if i != j:
                        rhs_hat[i] += 1j * K_vec[j] * tau_hat
        else:
            phi_max = 1.0
            rhs_hat -= nu * K2 * u_hat

        return leray_project(rhs_hat), u_max, phi_max

    kappas = [0.0, 0.001, 0.004, 0.012]
    results = {}

    for kap in kappas:
        t0_wall = time.time()
        u_hat = u_hat_init.copy()
        t_cur = 0.0
        step = 0
        t_arr, enst_arr, wmax_arr, mu_core_arr = [], [], [], []

        while t_cur < t_max - 1e-12:
            k1, u_max, phi_max = compute_rhs_and_max_rates(u_hat, kap)

            if step % 5 == 0:
                omega = curl_from_u_hat(u_hat)
                om_sq = omega[0]**2 + omega[1]**2 + omega[2]**2
                enst = 0.5 * float(np.mean(om_sq)) * vol
                wmax = float(np.sqrt(np.max(om_sq)))
                thresh = 1.0 / (kap if kap > 0.0 else 0.004)
                mu_core = float(np.mean(om_sq >= thresh))
                t_arr.append(t_cur)
                enst_arr.append(enst)
                wmax_arr.append(wmax)
                mu_core_arr.append(mu_core)

            # Адаптивный шаг CFL по адвекции и нелинейной вязкости
            dt_adv = 0.35 / max(u_max * k_cut, 1e-8)
            dt_diff = 0.45 / max(nu * phi_max * k_max_sq, 1e-8)
            dt = min(dt_adv, dt_diff, 0.002, t_max - t_cur)

            k2, _, _ = compute_rhs_and_max_rates(u_hat + 0.5 * dt * k1, kap)
            k3, _, _ = compute_rhs_and_max_rates(u_hat + 0.5 * dt * k2, kap)
            k4, _, _ = compute_rhs_and_max_rates(u_hat + dt * k3, kap)
            u_hat = u_hat + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)

            t_cur += dt
            step += 1

        # Финальная точка при t = t_max
        omega = curl_from_u_hat(u_hat)
        om_sq = omega[0]**2 + omega[1]**2 + omega[2]**2
        t_arr.append(t_cur)
        enst_arr.append(0.5 * float(np.mean(om_sq)) * vol)
        wmax_arr.append(float(np.sqrt(np.max(om_sq))))
        thresh = 1.0 / (kap if kap > 0.0 else 0.004)
        mu_core_arr.append(float(np.mean(om_sq >= thresh)))

        results[kap] = {
            "t": np.array(t_arr),
            "enst": np.array(enst_arr),
            "wmax": np.array(wmax_arr),
            "mu_core": np.array(mu_core_arr),
        }
        print(f"   kappa = {kap:<6.3f} | шагов = {step:<4d} | max E(t) = {np.max(enst_arr):8.2f} | "
              f"max |ω|_∞ = {np.max(wmax_arr):7.2f} | max μ(Ω_core) = {np.max(mu_core_arr):.5f} "
              f"({time.time() - t0_wall:.1f}s)")

    # Трёхпанельный график
    os.makedirs("figures", exist_ok=True)
    fig, axes = plt.subplots(1, 3, figsize=(15, 4.5), dpi=150)
    colors = {0.0: "crimson", 0.001: "darkorange", 0.004: "teal", 0.012: "navy"}
    labels = {
        0.0: "Классика ($\\kappa = 0$)",
        0.001: "Планк ($\\kappa = 0.001$)",
        0.004: "Планк ($\\kappa = 0.004$)",
        0.012: "Планк ($\\kappa = 0.012$)",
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

    # Панель (c): сравнение DNS с аналитической верхней границей Чебышёва μ(Ω_core) ≤ 2 E₀ κ
    kap_pos = np.array([0.001, 0.004, 0.012])
    mu_peaks = np.array([np.max(results[k]["mu_core"]) for k in kap_pos])
    kap_grid = np.linspace(0.0, 0.013, 100)
    # Доля объёма ядра μ(Ω_core)/(2π)³ ≤ (2 E_max κ)/(2π)³
    E_ref = float(np.max(results[0.001]["enst"]))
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
