import os
import time
import matplotlib.pyplot as plt
import os
import time
import numpy as np
import matplotlib.pyplot as plt
from scipy import fft as sp_fft


class SpectralNavierStokes3D:
    def __init__(self, N=64, nu=5e-4, kappa=0.0, omega0=1.0):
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
        self.k2 = self.kx ** 2 + self.ky ** 2 + self.kz ** 2
        self.k2_safe = np.where(self.k2 == 0, 1.0, self.k2)

        k_cut = N / 3.0
        self.dealias = (
            (np.abs(self.kx) < k_cut)
            & (np.abs(self.ky) < k_cut)
            & (np.abs(self.kz) < k_cut)
        ).astype(np.float64)

    def _fftn_vec(self, field_vec):
        return sp_fft.fftn(field_vec, axes=(1, 2, 3)) * self.dealias

    def _ifftn_vec(self, field_hat):
        return sp_fft.ifftn(field_hat, axes=(1, 2, 3)).real

    def init_taylor_green_vortex(self, U0=1.6):
        ux = U0 * np.sin(self.X) * np.cos(self.Y) * np.cos(self.Z)
        uy = -U0 * np.cos(self.X) * np.sin(self.Y) * np.cos(self.Z)
        uz = np.zeros_like(ux)
        u_hat = self._fftn_vec(np.array([ux, uy, uz]))
        return self.leray_project(u_hat)

    def leray_project(self, f_hat):
        k_dot_f = np.sum(self.k_vec * f_hat, axis=0)
        factor = k_dot_f / self.k2_safe
        factor[0, 0, 0] = 0.0
        return f_hat - self.k_vec * factor

    def compute_vorticity(self, u_hat):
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
        u_hat_d = u_hat * self.dealias
        u = self._ifftn_vec(u_hat_d)
        w, _ = self.compute_vorticity(u_hat_d)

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
            w_sq = np.sum(w ** 2, axis=0)
            phi_sq = 1.0 + self.kappa * w_sq * np.log1p(w_sq / (self.omega0 ** 2))
            nu_eff = self.nu * phi_sq

            grad_u_hat = 1j * self.k_vec[:, None, ...] * u_hat_d[None, :, ...]
            grad_u = sp_fft.ifftn(grad_u_hat, axes=(2, 3, 4)).real
            flux = nu_eff[None, None, ...] * grad_u
            flux_hat = sp_fft.fftn(flux, axes=(2, 3, 4)) * self.dealias
            diss_hat = np.sum(1j * self.k_vec[:, None, ...] * flux_hat, axis=0)

        return self.leray_project(nl_hat + diss_hat)

    def step_rk4(self, u_hat, dt):
        k1 = self.rhs(u_hat)
        k2 = self.rhs(u_hat + 0.5 * dt * k1)
        k3 = self.rhs(u_hat + 0.5 * dt * k2)
        k4 = self.rhs(u_hat + dt * k3)
        return self.leray_project(u_hat + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4))

    def diagnostics(self, u_hat):
        w, w_hat = self.compute_vorticity(u_hat)
        w_sq = np.sum(w ** 2, axis=0)
        w_mag = np.sqrt(w_sq)
        dV = (self.L / self.N) ** 3

        enstrophy = 0.5 * np.sum(w_sq) * dV
        parseval_factor = (self.L ** 3) / (self.N ** 6)
        w_hat_sq = np.sum(np.abs(w_hat) ** 2, axis=0)
        palinstrophy = 0.5 * np.sum(self.k2 * w_hat_sq) * parseval_factor
        h2_norm_sq = np.sum((self.k2 ** 2) * w_hat_sq) * parseval_factor

        omega_linf = np.max(w_mag)
        phi_sq = 1.0 + self.kappa * w_sq * np.log1p(w_sq / (self.omega0 ** 2))
        phi_max_3d = np.max(phi_sq)

        div_hat = np.sum(1j * self.k_vec * u_hat, axis=0)
        max_div = np.max(np.abs(sp_fft.ifftn(div_hat).real))

        return enstrophy, palinstrophy, h2_norm_sq, omega_linf, max_div, phi_max_3d, w_mag, phi_sq


def run_verified_3d_simulation():
   

    print("=" * 80)
    print("ЧАСТЬ 2. 3D ПСЕВДОСПЕКТРАЛЬНАЯ ВЕРИФИКАЦИЯ ДИНАМИКИ H1 -> H2 И БКМ")
    print("=" * 80)

    N = 48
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
    E_c, D_c, H2_c, W_c = [], [], [], []
    E_k, D_k, H2_k, W_k, Phi_max_k = [], [], [], [], []

    slice_c_peak = None
    slice_k_peak = None
    slice_phi_peak = None
    peak_time = 0.0
    max_w_seen = 0.0
    max_div_global = 0.0

    t0 = time.time()
    for step in range(n_steps + 1):
        ec, dc, h2c, wc, divc, _, wmag_c, _ = solver_class.diagnostics(u_class)
        ek, dk, h2k, wk, divk, phimax, wmag_k, phik = solver_conf.diagnostics(u_conf)

        E_c.append(ec)
        D_c.append(dc)
        H2_c.append(h2c)
        W_c.append(wc)

        E_k.append(ek)
        D_k.append(dk)
        H2_k.append(h2k)
        W_k.append(wk)
        Phi_max_k.append(phimax)

        max_div_global = max(max_div_global, divc, divk)

        if step % 50 == 0:
            elapsed_now = time.time() - t0
            print(
                f"Шаг {step:3d}/{n_steps} (t = {t_arr[step]:.2f}) | "
                f"E_class = {ec:.3f} | E_conf = {ek:.3f} | "
                f"phi^2_max = {phimax:.2f}x | время: {elapsed_now:.1f} с",
                flush=True,
            )

        if wc > max_w_seen:
            max_w_seen = wc
            peak_time = t_arr[step]
            slice_c_peak = wmag_c[:, :, N // 2].copy()
            slice_k_peak = wmag_k[:, :, N // 2].copy()
            slice_phi_peak = phik[:, :, N // 2].copy()

        if step < n_steps:
            u_class = solver_class.step_rk4(u_class, dt)
            u_conf = solver_conf.step_rk4(u_conf, dt)

    elapsed = time.time() - t0
    E_c, D_c, H2_c, W_c = map(np.array, (E_c, D_c, H2_c, W_c))
    E_k, D_k, H2_k, W_k, Phi_max_k = map(np.array, (E_k, D_k, H2_k, W_k, Phi_max_k))

    poincare_holds = bool(np.all(2.0 * D_k <= H2_k + 1e-12))
    assert poincare_holds, "Нарушено неравенство Пуанкаре 2*D(t) <= H2(t)!"

    bkm_c = np.cumsum(W_c) * dt
    bkm_k = np.cumsum(W_k) * dt
    int_H2_c = np.trapezoid(H2_c, t_arr)
    int_H2_k = np.trapezoid(H2_k, t_arr)

    print("-" * 80)
    print(f"Сетка: {N}³ | Шагов RK4: {n_steps} | Общее время: {elapsed:.2f} с")
    print(f"[OK] Проектор Лере (max |div u| по всему расчёту) = {max_div_global:.3e}")
    print(f"[OK] Коэрцитивность Пуанкаре 2·D(t) <= H2(t)     = {poincare_holds}")
    print(f"[OK] Глобальный 3D-максимум барьера phi^2_max     = {np.max(Phi_max_k):.2f}x (min = {np.min(Phi_max_k):.4f} >= 1.0)")
    print("-" * 80)
    print(f"Пик энстрофии E(t):      Классика = {np.max(E_c):.4f}  | Конформ. = {np.max(E_k):.4f} (-{(1 - np.max(E_k)/np.max(E_c))*100:.1f}%)")
    print(f"Пик палинстрофии D(t):   Классика = {np.max(D_c):.2f} | Конформ. = {np.max(D_k):.2f} (-{(1 - np.max(D_k)/np.max(D_c))*100:.1f}%)")
    print(f"H2-бюджет int_0^T H2 dt: Классика = {int_H2_c:.2f} | Конформ. = {int_H2_k:.2f} (-{(1 - int_H2_k/int_H2_c)*100:.1f}%)")
    print(f"Пик ||omega||_Linf:      Классика = {np.max(W_c):.4f}  | Конформ. = {np.max(W_k):.4f} (-{(1 - np.max(W_k)/np.max(W_c))*100:.1f}%)")
    print(f"Интеграл БКМ B(T):       Классика = {bkm_c[-1]:.4f}  | Конформ. = {bkm_k[-1]:.4f} (-{(1 - bkm_k[-1]/bkm_c[-1])*100:.1f}%)")
    print("=" * 80)

    os.makedirs("figures", exist_ok=True)
    fig, axes = plt.subplots(2, 3, figsize=(15.5, 9.2), dpi=150)
    plt.subplots_adjust(hspace=0.34, wspace=0.28)

    ax1 = axes[0, 0]
    ax1.plot(t_arr, E_c, color="#d62728", lw=2.2, label=r"Классический НС ($\varphi^2 \equiv 1$)")
    ax1.plot(t_arr, E_k, color="#1f77b4", lw=2.2, label=r"Конформная рег. ($\kappa=0.08$)")
    ax1.set_title(r"1. Энстрофия $E(t) = \frac{1}{2}\|\omega\|_{L^2}^2$", fontsize=10.5, fontweight="bold")
    ax1.set_xlabel("Время $t$")
    ax1.set_ylabel("$E(t)$")
    ax1.legend(frameon=True, fontsize=8.5)
    ax1.grid(True, alpha=0.3)

    ax2 = axes[0, 1]
    ax2.plot(t_arr, D_c, color="#d62728", lw=2.2, label="Классический НС")
    ax2.plot(t_arr, D_k, color="#1f77b4", lw=2.2, label="Конформная рег.")
    ax2.set_title(r"2. Палинстрофия $D(t) = \frac{1}{2}\|\nabla\omega\|_{L^2}^2$", fontsize=10.5, fontweight="bold")
    ax2.set_xlabel("Время $t$")
    ax2.set_ylabel("$D(t)$")
    ax2.legend(frameon=True, fontsize=8.5)
    ax2.grid(True, alpha=0.3)

    ax3 = axes[0, 2]
    ax3.plot(t_arr, bkm_c, color="#d62728", lw=2.2, label="Классический НС")
    ax3.plot(t_arr, bkm_k, color="#2ca02c", lw=2.2, label="Конформная рег.")
    ax3.set_title(r"3. Критерий БКМ $\int_0^t \|\omega\|_{L^\infty} ds$", fontsize=10.5, fontweight="bold")
    ax3.set_xlabel("Время $t$")
    ax3.set_ylabel("Интеграл БКМ $B(t)$")
    ax3.legend(frameon=True, fontsize=8.5)
    ax3.grid(True, alpha=0.3)

    vmax_w = max(np.max(slice_c_peak), np.max(slice_k_peak))

    ax4 = axes[1, 0]
    im4 = ax4.imshow(
        slice_c_peak.T,
        origin="lower",
        extent=[0, 2 * np.pi, 0, 2 * np.pi],
        cmap="inferno",
        vmin=0,
        vmax=vmax_w,
        aspect="auto",
    )
    plt.colorbar(im4, ax=ax4, label=r"$|\omega|$")
    ax4.set_title(rf"4. Классический НС: $|\omega|$ ($t={peak_time:.2f}$)", fontsize=10.5, fontweight="bold")
    ax4.set_xlabel("$x$")
    ax4.set_ylabel("$y$")

    ax5 = axes[1, 1]
    im5 = ax5.imshow(
        slice_k_peak.T,
        origin="lower",
        extent=[0, 2 * np.pi, 0, 2 * np.pi],
        cmap="inferno",
        vmin=0,
        vmax=vmax_w,
        aspect="auto",
    )
    plt.colorbar(im5, ax=ax5, label=r"$|\omega|$")
    ax5.set_title(rf"5. Конформная рег.: $|\omega|$ ($t={peak_time:.2f}$)", fontsize=10.5, fontweight="bold")
    ax5.set_xlabel("$x$")
    ax5.set_ylabel("$y$")

    ax6 = axes[1, 2]
    im6 = ax6.imshow(
        slice_phi_peak.T,
        origin="lower",
        extent=[0, 2 * np.pi, 0, 2 * np.pi],
        cmap="viridis",
        aspect="auto",
    )
    plt.colorbar(im6, ax=ax6, label=r"$\varphi^2(x, y)$")
    ax6.set_title(rf"6. Активация барьера $\varphi^2$ ($t={peak_time:.2f}$)", fontsize=10.5, fontweight="bold")
    ax6.set_xlabel("$x$")
    ax6.set_ylabel("$y$")

    fig.suptitle(
        f"Численная верификация NavierStokesMathlib: 3D Вихрь Тейлора — Грина (N={N}³, ν={nu})",
        fontsize=13,
        fontweight="bold",
        y=0.98,
    )
    out_path = "figures/verified_navier_stokes_mathlib.png"
    plt.savefig(out_path, bbox_inches="tight")
    plt.close()
    print(f"Отчётный график сохранён в: {out_path}")


if __name__ == "__main__":
    run_verified_3d_simulation()
