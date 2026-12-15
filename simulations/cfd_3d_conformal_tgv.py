import os
import time
import numpy as np
import matplotlib.pyplot as plt
from scipy import fft as sp_fft


class SpectralNavierStokes3D:
    """
    Высокопроизводительный 3D псевдоспектральный солвер уравнений Навье — Стокса
    на периодическом кубе [0, 2*pi]^3 с многопоточным батчевым БПФ (scipy.fft, workers=-1)
    и локальной конформно-планковской вязкостью:
        nu_eff(x, t) = nu * phi^2(x, t),
        phi^2(x, t) = 1 + kappa * |omega(x, t)|^2 * ln(1 + |omega(x, t)|^2 / omega_0^2)
    """

    def __init__(self, N=48, nu=5e-4, kappa=0.0, omega0=1.0):
        self.N = N
        self.L = 2.0 * np.pi
        self.nu = nu
        self.kappa = kappa
        self.omega0 = omega0

        x1d = np.linspace(0, self.L, N, endpoint=False)
        self.X, self.Y, self.Z = np.meshgrid(x1d, x1d, x1d, indexing="ij")

        k1d = sp_fft.fftfreq(N, d=1.0 / N)
        self.kx, self.ky, self.kz = np.meshgrid(k1d, k1d, k1d, indexing="ij")
        self.k_vec = np.array([self.kx, self.ky, self.kz])
        self.k2 = self.kx**2 + self.ky**2 + self.kz**2
        self.k2_safe = np.where(self.k2 == 0, 1.0, self.k2)

        # Маска деалиасинга (правило 2/3 Орзага)
        k_cut = N / 3.0
        self.dealias = (
            (np.abs(self.kx) < k_cut)
            & (np.abs(self.ky) < k_cut)
            & (np.abs(self.kz) < k_cut)
        ).astype(np.float64)

    def _fftn_vec(self, field_vec):
        """Батчевое 3D БПФ по всем 3 компонентам одновременно."""
        return sp_fft.fftn(field_vec, axes=(1, 2, 3), workers=-1) * self.dealias

    def _ifftn_vec(self, field_hat):
        """Батчевое обратное 3D БПФ по всем 3 компонентам одновременно."""
        return sp_fft.ifftn(field_hat, axes=(1, 2, 3), workers=-1).real

    def init_taylor_green_vortex(self, U0=1.6):
        """Классический 3D-вихрь Тейлора — Грина."""
        ux = U0 * np.sin(self.X) * np.cos(self.Y) * np.cos(self.Z)
        uy = -U0 * np.cos(self.X) * np.sin(self.Y) * np.cos(self.Z)
        uz = np.zeros_like(ux)
        u_hat = self._fftn_vec(np.array([ux, uy, uz]))
        return self.leray_project(u_hat)

    def leray_project(self, f_hat):
        """Точный проектор Лере — Гельмгольца P(f) = f - grad(Delta^-1 div f)."""
        k_dot_f = np.sum(self.k_vec * f_hat, axis=0)
        factor = k_dot_f / self.k2_safe
        factor[0, 0, 0] = 0.0
        return f_hat - self.k_vec * factor

    def compute_vorticity(self, u_hat):
        """Вычисление завихрённости omega = curl(u) в k- и x-пространствах."""
        w_hat = np.array(
            [
                1j * (self.ky * u_hat[2] - self.kz * u_hat[1]),
                1j * (self.kz * u_hat[0] - self.kx * u_hat[2]),
                1j * (self.kx * u_hat[1] - self.ky * u_hat[0]),
            ]
        )
        w = self._ifftn_vec(w_hat)
        return w, w_hat

    def rhs(self, u_hat):
        """Правая часть 3D-уравнений Навье — Стокса с батчевым расчётом конформной вязкости."""
        u_hat_d = u_hat * self.dealias
        u = self._ifftn_vec(u_hat_d)
        w, _ = self.compute_vorticity(u_hat_d)

        # Конвективный член (u x omega)
        cross = np.array(
            [
                u[1] * w[2] - u[2] * w[1],
                u[2] * w[0] - u[0] * w[2],
                u[0] * w[1] - u[1] * w[0],
            ]
        )
        nl_hat = self._fftn_vec(cross)

        if self.kappa == 0.0:
            diss_hat = -self.nu * self.k2 * u_hat_d
        else:
            w_sq = np.sum(w**2, axis=0)
            phi_sq = 1.0 + self.kappa * w_sq * np.log1p(w_sq / (self.omega0**2))
            nu_eff = self.nu * phi_sq

            # Батчевый расчёт градиентов du_i / dx_j (тензор 3x3xNxNxN)
            grad_u_hat = 1j * self.k_vec[:, None, ...] * u_hat_d[None, :, ...]
            grad_u = sp_fft.ifftn(grad_u_hat, axes=(2, 3, 4), workers=-1).real
            flux = nu_eff[None, None, ...] * grad_u
            flux_hat = sp_fft.fftn(flux, axes=(2, 3, 4), workers=-1) * self.dealias
            diss_hat = np.sum(1j * self.k_vec[:, None, ...] * flux_hat, axis=0)

        return self.leray_project(nl_hat + diss_hat)

    def step_rk4(self, u_hat, dt):
        k1 = self.rhs(u_hat)
        k2 = self.rhs(u_hat + 0.5 * dt * k1)
        k3 = self.rhs(u_hat + 0.5 * dt * k2)
        k4 = self.rhs(u_hat + dt * k3)
        return self.leray_project(u_hat + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4))

    def diagnostics(self, u_hat):
        w, _ = self.compute_vorticity(u_hat)
        w_sq = np.sum(w**2, axis=0)
        w_mag = np.sqrt(w_sq)
        dV = (self.L / self.N) ** 3
        enstrophy = 0.5 * np.sum(w_sq) * dV
        omega_linf = np.max(w_mag)
        phi_sq = 1.0 + self.kappa * w_sq * np.log1p(w_sq / (self.omega0**2))

        div_hat = np.sum(1j * self.k_vec * u_hat, axis=0)
        max_div = np.max(np.abs(sp_fft.ifftn(div_hat, workers=-1).real))
        return enstrophy, omega_linf, max_div, w_mag, phi_sq


def run_3d_cfd_comparison():
    print("=" * 74)
    print("3D ПСЕВДОСПЕКТРАЛЬНЫЙ CFD-ТЕСТ: ВИХРЬ ТЕЙЛОРА — ГРИНА НА КУБЕ [0, 2π]³")
    print("=" * 74)

    N = 64
    nu = 5e-4
    kappa_conf = 0.08
    T_end = 3.2
    dt = 0.008
    n_steps = int(T_end / dt)

    solver_class = SpectralNavierStokes3D(N=N, nu=nu, kappa=0.0)
    solver_conf = SpectralNavierStokes3D(N=N, nu=nu, kappa=kappa_conf, omega0=1.0)

    u_class = solver_class.init_taylor_green_vortex(U0=1.6)
    u_conf = solver_conf.init_taylor_green_vortex(U0=1.6)

    t_arr = np.linspace(0.0, T_end, n_steps + 1)
    E_class, W_class = [], []
    E_conf, W_conf = [], []
    slice_class_peak = None
    slice_conf_peak = None
    slice_phi_peak = None
    peak_time = 0.0
    max_w_seen = 0.0

    t0 = time.time()
    for step in range(n_steps + 1):
        ec, wc, divc, wmag_c, _ = solver_class.diagnostics(u_class)
        ek, wk, divk, wmag_k, phi_k = solver_conf.diagnostics(u_conf)

        E_class.append(ec)
        W_class.append(wc)
        E_conf.append(ek)
        W_conf.append(wk)

        if wc > max_w_seen:
            max_w_seen = wc
            peak_time = t_arr[step]
            slice_class_peak = wmag_c[:, :, N // 2].copy()
            slice_conf_peak = wmag_k[:, :, N // 2].copy()
            slice_phi_peak = phi_k[:, :, N // 2].copy()

        if step < n_steps:
            u_class = solver_class.step_rk4(u_class, dt)
            u_conf = solver_conf.step_rk4(u_conf, dt)

    elapsed = time.time() - t0
    E_class = np.array(E_class)
    W_class = np.array(W_class)
    E_conf = np.array(E_conf)
    W_conf = np.array(W_conf)

    bkm_class = np.cumsum(W_class) * dt
    bkm_conf = np.cumsum(W_conf) * dt

    print(f"Сетка: {N}x{N}x{N}, шагов RK4: {n_steps}, время расчёта: {elapsed:.2f} с")
    print(f"Макс. дивергенция проектора Лере     = {divk:.3e}")
    print(f"Пик энстрофии E_L (классика)         = {np.max(E_class):.4f} (рост в {np.max(E_class)/E_class[0]:.2f}x)")
    print(f"Пик энстрофии E_L (конформ. рег.)    = {np.max(E_conf):.4f} (подавление пика на {(1 - np.max(E_conf)/np.max(E_class))*100:.1f}%)")
    print(f"Пик завихрённости ||ω||_L∞ (классика)= {np.max(W_class):.4f}")
    print(f"Пик завихрённости ||ω||_L∞ (конформ.)= {np.max(W_conf):.4f}")
    print(f"Макс. усиление вязкости phi^2_max    = {np.max(slice_phi_peak):.2f}x")
    print(f"Интеграл БКМ на [0, T] (классика)    = {bkm_class[-1]:.4f}")
    print(f"Интеграл БКМ на [0, T] (конформ.)    = {bkm_conf[-1]:.4f}")
    print("=" * 74)

    # ========================================================================
    # ПОСТРОЕНИЕ 6-ПАНЕЛЬНОГО ГРАФИКА СРАВНЕНИЯ (2x3)
    # ========================================================================
    os.makedirs("figures", exist_ok=True)
    fig, axes = plt.subplots(2, 3, figsize=(15, 9), dpi=150)
    plt.subplots_adjust(hspace=0.34, wspace=0.28)

    # Панель 1: Энстрофия E_L(t)
    ax1 = axes[0, 0]
    ax1.plot(t_arr, E_class, color="#d62728", lw=2.2, label=r"Классика ($\varphi^2 \equiv 1$)")
    ax1.plot(t_arr, E_conf, color="#1f77b4", lw=2.2, label=r"Конформная рег. ($\kappa=0.08$)")
    ax1.set_title("1. Подавление роста энстрофии $E_L(t)$", fontsize=10.5, fontweight="bold")
    ax1.set_xlabel("Время $t$")
    ax1.set_ylabel(r"Энстрофия $E_L(t)$")
    ax1.legend(frameon=True, fontsize=8.5)
    ax1.grid(True, alpha=0.3)

    # Панель 2: Пиковая завихрённость ||omega||_{L^inf}
    ax2 = axes[0, 1]
    ax2.plot(t_arr, W_class, color="#d62728", lw=2.2, label="Классический 3D НС")
    ax2.plot(t_arr, W_conf, color="#1f77b4", lw=2.2, label="Конформная регуляризация")
    ax2.set_title(r"2. Срыв пика $\|\omega(t)\|_{L^\infty}$", fontsize=10.5, fontweight="bold")
    ax2.set_xlabel("Время $t$")
    ax2.set_ylabel(r"Максимум $\|\omega\|_{L^\infty}$")
    ax2.legend(frameon=True, fontsize=8.5)
    ax2.grid(True, alpha=0.3)

    # Панель 3: Интеграл БКМ
    ax3 = axes[0, 2]
    ax3.plot(t_arr, bkm_class, color="#d62728", lw=2.2, label="Интеграл БКМ (классика)")
    ax3.plot(t_arr, bkm_conf, color="#2ca02c", lw=2.2, label="Интеграл БКМ (конформ. рег.)")
    ax3.set_title(r"3. Интеграл БКМ $\int_0^t \|\omega\|_{L^\infty} ds$", fontsize=10.5, fontweight="bold")
    ax3.set_xlabel("Время $t$")
    ax3.set_ylabel(r"Интеграл БКМ $B(t)$")
    ax3.legend(frameon=True, fontsize=8.5)
    ax3.grid(True, alpha=0.3)

    vmax_w = max(np.max(slice_class_peak), np.max(slice_conf_peak))

    # Панель 4: 2D-срез классики в момент пика
    ax4 = axes[1, 0]
    im4 = ax4.imshow(
        slice_class_peak.T,
        origin="lower",
        extent=[0, 2 * np.pi, 0, 2 * np.pi],
        cmap="inferno",
        vmin=0,
        vmax=vmax_w,
        aspect="auto",
    )
    plt.colorbar(im4, ax=ax4, label=r"$|\omega|$")
    ax4.set_title(rf"4. Классический НС: $|\omega|$ ($t={peak_time:.2f}$)", fontsize=10.5, fontweight="bold")
    ax4.set_xlabel("Координата $x$")
    ax4.set_ylabel("Координата $y$")

    # Панель 5: 2D-срез конформной регуляризации в момент пика
    ax5 = axes[1, 1]
    im5 = ax5.imshow(
        slice_conf_peak.T,
        origin="lower",
        extent=[0, 2 * np.pi, 0, 2 * np.pi],
        cmap="inferno",
        vmin=0,
        vmax=vmax_w,
        aspect="auto",
    )
    plt.colorbar(im5, ax=ax5, label=r"$|\omega|$")
    ax5.set_title(rf"5. Конформ. рег.: $|\omega|$ ($t={peak_time:.2f}$)", fontsize=10.5, fontweight="bold")
    ax5.set_xlabel("Координата $x$")
    ax5.set_ylabel("Координата $y$")

    # Панель 6: Карта локального конформного множителя вязкости phi^2(x, y, z=pi)
    ax6 = axes[1, 2]
    im6 = ax6.imshow(
        slice_phi_peak.T,
        origin="lower",
        extent=[0, 2 * np.pi, 0, 2 * np.pi],
        cmap="viridis",
        aspect="auto",
    )
    plt.colorbar(im6, ax=ax6, label=r"$\varphi^2(x, y)$")
    ax6.set_title(rf"6. Активация барьера $\varphi^2(x,y)$ ($t={peak_time:.2f}$)", fontsize=10.5, fontweight="bold")
    ax6.set_xlabel("Координата $x$")
    ax6.set_ylabel("Координата $y$")

    fig.suptitle(
        f"3D псевдоспектральное моделирование вихря Тейлора — Грина (N={N}³, ν={nu})",
        fontsize=13,
        fontweight="bold",
        y=0.98,
    )
    out_path = "figures/cfd_3d_conformal_tgv.png"
    plt.savefig(out_path, bbox_inches="tight")
    plt.close()
    print(f"График сохранён в: {out_path}")


if __name__ == "__main__":
    run_3d_cfd_comparison()
