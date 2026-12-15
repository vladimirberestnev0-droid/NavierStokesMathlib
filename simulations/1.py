import numpy as np


def verify_lean4_theorems():
    print("=" * 80)
    print("ЧАСТЬ 1. ЧИСЛЕННАЯ ВЕРИФИКАЦИЯ ФОРМУЛ И НЕРАВЕНСТВ NAVIERSTOKESMATHLIB")
    print("=" * 80)

    # 1.1. OneLoopEffectiveAction.lean & RelativisticFluidGravityLimit.lean
    G, c, hbar = 1.0, 1.0, 1.0
    l_P_sq = hbar * G / (c ** 3)
    alpha = 1.0
    omega0 = 1.0
    omega_norm = 1.0

    # Уравнение Райчаудхури: R = |omega|^2 / c^2
    R = (omega_norm ** 2) / (c ** 2)
    L_EH = R
    Gamma_1loop = alpha * l_P_sq * (R ** 2) * np.log(1.0 + (omega_norm ** 2) / (omega0 ** 2))
    L_eff = L_EH + Gamma_1loop

    # Конформный фактор из PlanckPhysicalBridge:
    kappa_1loop = alpha * (l_P_sq / (c ** 2))
    phi_sq = 1.0 + kappa_1loop * (omega_norm ** 2) * np.log(1.0 + (omega_norm / omega0) ** 2)

    ratio_lagrangian = L_eff / L_EH
    exact_target = 1.0 + np.log(2.0)

    assert np.isclose(ratio_lagrangian, phi_sq, rtol=1e-15), "Ошибка тождества L_eff/R = phi^2!"
    assert np.isclose(phi_sq, exact_target, rtol=1e-15), "Ошибка свидетеля 1 + ln(2)!"
    print(f"[OK] OneLoopEffectiveAction: L_eff / R = {ratio_lagrangian:.10f} == phi^2 (1 + ln 2)")

    # Проверка принципа соответствия (PlanckPhysicalBridge)
    l_P_phys = 1.616255e-35
    c_phys = 2.99792458e8
    omega0_planck = c_phys / l_P_phys
    Omega_max_lab = 1e4
    kappa_rel_phys = (l_P_phys / c_phys) ** 2

    dev_bound = kappa_rel_phys * (Omega_max_lab ** 2) * np.log1p((Omega_max_lab / omega0_planck) ** 2)
    phi_sq_planck_freq = 1.0 + kappa_rel_phys * (omega0_planck ** 2) * np.log1p(1.0)

    assert phi_sq_planck_freq >= 1.0 + np.log(2.0) - 1e-15
    print(f"[OK] PlanckPhysicalBridge: Отклонение при |w|=10^4 с^-1 <= {dev_bound:.3e}")
    print(f"[OK] PlanckPhysicalBridge: Барьер на планковской частоте phi^2 = {phi_sq_planck_freq:.6f} >= 1 + ln 2")

    # 1.2. EpsteinZeta3D.lean (Сходимость ряда Z_3(2) = sum_{k != 0} |k|^-4)
    N_shell = 60
    grid_1d = np.arange(-N_shell, N_shell + 1, dtype=np.float64)
    kx, ky, kz = np.meshgrid(grid_1d, grid_1d, grid_1d, indexing="ij")
    k_norm_sq = kx ** 2 + ky ** 2 + kz ** 2
    shell_rad = np.maximum(np.abs(kx), np.maximum(np.abs(ky), np.abs(kz)))

    mask_nonzero = shell_rad > 0
    epstein_terms = np.zeros_like(k_norm_sq)
    epstein_terms[mask_nonzero] = 1.0 / (k_norm_sq[mask_nonzero] ** 2)

    shell_violations = 0
    for n in range(1, N_shell + 1):
        shell_sum = np.sum(epstein_terms[shell_rad == n])
        majorant = 54.0 / (n ** 2)
        if shell_sum > majorant + 1e-12:
            shell_violations += 1

    z3_partial = np.sum(epstein_terms)
    z3_exact_ref = 16.53231595976167
    assert shell_violations == 0, "Нарушена мажоранта оболочки 54 / n^2!"
    print(f"[OK] EpsteinZeta3D: Оболочки n=1..{N_shell} <= 54/n^2; Z_3(2) ≈ {z3_partial:.6f} (эталон {z3_exact_ref:.6f})")

    # 1.3. H1ToH2BudgetBridge.lean (witness_closed_h1_to_h2_budget)
    nu_w, l_P_w, C_nl, c_P = 1.0, 1.0, 0.25, 0.5
    k_palin_w = (l_P_w ** 4) / nu_w
    assert 2.0 * C_nl <= nu_w * k_palin_w * c_P, "Не выполнен порог h_planck_quadratic_threshold!"

    T_test = 5.0
    s_grid = np.linspace(0.0, T_test, 10001)
    D_s = 2.0 * np.exp(-s_grid)
    H2_s = np.exp(-s_grid)
    phi_min_s = 1.0 + k_palin_w * D_s
    nonlin_s = 0.25 * (D_s ** 2)

    rhs_absorb = 0.5 * (nu_w * phi_min_s * H2_s)
    assert np.all(nonlin_s <= rhs_absorb + 1e-14), "Нарушена лемма поглощения нелинейности!"

    int_H2 = np.trapezoid(H2_s, s_grid)
    budget_bound = (2.0 / nu_w) * D_s[0]
    assert D_s[-1] <= D_s[0] and int_H2 <= budget_bound + 1e-12
    print(f"[OK] H1ToH2BudgetBridge: int_0^T H2 ds = {int_H2:.6f} <= {budget_bound:.6f} = (2/nu)D(0)")
    print("=" * 80 + "\n")


if __name__ == "__main__":
    verify_lean4_theorems()

import numpy as np
from scipy import fft as sp_fft


class SpectralNavierStokes3D:
    """
    3D псевдоспектральный солвер уравнений Навье — Стокса на периодическом кубе [0, 2*pi]^3
    с проверкой априорных оценок H1->H2 бюджета и критерия БКМ из NavierStokesMathlib.
    """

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
        return sp_fft.fftn(field_vec, axes=(1, 2, 3), workers=-1) * self.dealias

    def _ifftn_vec(self, field_hat):
        return sp_fft.ifftn(field_hat, axes=(1, 2, 3), workers=-1).real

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
        w, w_hat = self.compute_vorticity(u_hat)
        w_sq = np.sum(w ** 2, axis=0)
        w_mag = np.sqrt(w_sq)
        dV = (self.L / self.N) ** 3

        # Энстрофия E(t) = 0.5 * ||omega||_{L^2}^2
        enstrophy = 0.5 * np.sum(w_sq) * dV

        # Палинстрофия D(t) и H^2-норма через теорему Парсеваля
        parseval_factor = (self.L ** 3) / (self.N ** 6)
        w_hat_sq = np.sum(np.abs(w_hat) ** 2, axis=0)
        palinstrophy = 0.5 * np.sum(self.k2 * w_hat_sq) * parseval_factor
        h2_norm_sq = np.sum((self.k2 ** 2) * w_hat_sq) * parseval_factor

        omega_linf = np.max(w_mag)
        phi_sq = 1.0 + self.kappa * w_sq * np.log1p(w_sq / (self.omega0 ** 2))
        phi_max_3d = np.max(phi_sq)

        div_hat = np.sum(1j * self.k_vec * u_hat, axis=0)
        max_div = np.max(np.abs(sp_fft.ifftn(div_hat, workers=-1).real))

        return enstrophy, palinstrophy, h2_norm_sq, omega_linf, max_div, phi_max_3d, w_mag, phi_sq

import numpy as np

def verify_lean4_theorems():
    print("=" * 80)
    print("ЧАСТЬ 1. ЧИСЛЕННАЯ ВЕРИФИКАЦИЯ ФОРМУЛ И НЕРАВЕНСТВ NAVIERSTOKESMATHLIB")
    print("=" * 80)

    # ------------------------------------------------------------------------
    # 1.1. OneLoopEffectiveAction.lean & RelativisticFluidGravityLimit.lean
    # ------------------------------------------------------------------------
    G, c, hbar = 1.0, 1.0, 1.0
    l_P_sq = hbar * G / (c ** 3)
    alpha = 1.0
    omega0 = 1.0
    omega_norm = 1.0

    R = (omega_norm ** 2) / (c ** 2)
    L_EH = R
    Gamma_1loop = alpha * l_P_sq * (R ** 2) * np.log(1.0 + (omega_norm ** 2) / (omega0 ** 2))
    L_eff = L_EH + Gamma_1loop

    kappa_1loop = alpha * (l_P_sq / (c ** 2))
    phi_sq = 1.0 + kappa_1loop * (omega_norm ** 2) * np.log(1.0 + (omega_norm / omega0) ** 2)

    ratio_lagrangian = L_eff / L_EH
    exact_target = 1.0 + np.log(2.0)

    assert np.isclose(ratio_lagrangian, phi_sq, rtol=1e-15), "Ошибка тождества L_eff/R = phi^2!"
    assert np.isclose(phi_sq, exact_target, rtol=1e-15), "Ошибка свидетеля 1 + ln(2)!"
    print(f"[OK] OneLoopEffectiveAction: L_eff / R = {ratio_lagrangian:.10f} == phi^2 (1 + ln 2)")

    # ------------------------------------------------------------------------
    # 1.2. PlanckPhysicalBridge.lean (Принцип соответствия и порог активации)
    # ------------------------------------------------------------------------
    l_P_phys = 1.616255e-35
    c_phys = 2.99792458e8
    omega0_planck = c_phys / l_P_phys
    Omega_max_lab = 1e4
    kappa_rel_phys = (l_P_phys / c_phys) ** 2

    dev_bound = kappa_rel_phys * (Omega_max_lab ** 2) * np.log1p((Omega_max_lab / omega0_planck) ** 2)
    phi_sq_planck_freq = 1.0 + kappa_rel_phys * (omega0_planck ** 2) * np.log1p(1.0)

    assert phi_sq_planck_freq >= 1.0 + np.log(2.0) - 1e-15
    print(f"[OK] PlanckPhysicalBridge: Отклонение при |w|=10^4 с^-1 <= {dev_bound:.3e}")
    print(f"[OK] PlanckPhysicalBridge: Барьер на планковской частоте phi^2 = {phi_sq_planck_freq:.6f} >= 1 + ln 2")

    # ------------------------------------------------------------------------
    # 1.3. EpsteinZeta3D.lean (Сходимость ряда Z_3(2) = sum_{k != 0} |k|^-4)
    # ------------------------------------------------------------------------
    N_shell = 60
    grid_1d = np.arange(-N_shell, N_shell + 1, dtype=np.float64)
    kx, ky, kz = np.meshgrid(grid_1d, grid_1d, grid_1d, indexing="ij")
    k_norm_sq = kx ** 2 + ky ** 2 + kz ** 2
    shell_rad = np.maximum(np.abs(kx), np.maximum(np.abs(ky), np.abs(kz)))

    mask_nonzero = shell_rad > 0
    epstein_terms = np.zeros_like(k_norm_sq)
    epstein_terms[mask_nonzero] = 1.0 / (k_norm_sq[mask_nonzero] ** 2)

    shell_violations = 0
    for n in range(1, N_shell + 1):
        shell_sum = np.sum(epstein_terms[shell_rad == n])
        majorant = 54.0 / (n ** 2)
        if shell_sum > majorant + 1e-12:
            shell_violations += 1

    z3_partial = np.sum(epstein_terms)
    z3_exact_ref = 16.53231595976167
    assert shell_violations == 0, "Нарушена мажоранта оболочки 54 / n^2!"
    print(f"[OK] EpsteinZeta3D: Оболочки n=1..{N_shell} <= 54/n^2; Z_3(2) ≈ {z3_partial:.6f} (эталон {z3_exact_ref:.6f})")

    # ------------------------------------------------------------------------
    # 1.4. H1ToH2BudgetBridge.lean (witness_closed_h1_to_h2_budget)
    # ------------------------------------------------------------------------
    nu_w, l_P_w, C_nl, c_P = 1.0, 1.0, 0.25, 0.5
    k_palin_w = (l_P_w ** 4) / nu_w
    assert 2.0 * C_nl <= nu_w * k_palin_w * c_P, "Не выполнен порог h_planck_quadratic_threshold!"

    T_test = 5.0
    s_grid = np.linspace(0.0, T_test, 10001)
    D_s = 2.0 * np.exp(-s_grid)
    H2_s = np.exp(-s_grid)
    phi_min_s = 1.0 + k_palin_w * D_s
    nonlin_s = 0.25 * (D_s ** 2)

    rhs_absorb = 0.5 * (nu_w * phi_min_s * H2_s)
    assert np.all(nonlin_s <= rhs_absorb + 1e-14), "Нарушена лемма поглощения нелинейности!"

    int_H2 = np.trapezoid(H2_s, s_grid)
    budget_bound = (2.0 / nu_w) * D_s[0]
    assert D_s[-1] <= D_s[0] and int_H2 <= budget_bound + 1e-12
    print(f"[OK] H1ToH2BudgetBridge: int_0^T H2 ds = {int_H2:.6f} <= {budget_bound:.6f} = (2/nu)D(0)")

    # ------------------------------------------------------------------------
    # 1.5. WaldEntropyViscosity.lean (hasDerivAt_waldOneLoopLagrangian)
    # ------------------------------------------------------------------------
    def wald_lagrangian(R_val, alpha_v=1.0, l_p2=1.0, R0_v=1.0):
        return R_val + alpha_v * l_p2 * (
            0.5 * (R_val ** 2) * np.log(1.0 + R_val / R0_v)
            - 0.25 * (R_val ** 2)
            + 0.5 * R0_v * R_val
            - 0.5 * (R0_v ** 2) * np.log(1.0 + R_val / R0_v)
        )

    R_test = 1.0
    eps = 1e-7
    dL_dR_num = (wald_lagrangian(R_test + eps) - wald_lagrangian(R_test - eps)) / (2.0 * eps)
    dL_dR_exact = 1.0 + 1.0 * 1.0 * R_test * np.log(1.0 + R_test / 1.0)
    assert np.isclose(dL_dR_num, dL_dR_exact, rtol=1e-12), "Ошибка производной лагранжиана Вальда!"
    assert np.isclose(dL_dR_exact, phi_sq, rtol=1e-15), "Ошибка связи dL_Wald/dR == phi^2!"
    print(f"[OK] WaldEntropyViscosity: dL_Wald/dR = {dL_dR_exact:.10f} (числ. {dL_dR_num:.10f}) == phi^2")

    # ------------------------------------------------------------------------
    # 1.6. BiotSavartPlanckCutoff.lean (biotSavartRadialCutoffIntegral_eq)
    # ------------------------------------------------------------------------
    l_P_bs = 1.0
    a_bs = 1.0   # радиус отскока горловины a >= l_P
    L_bs = 2.0   # размер куба L >= a
    r_grid = np.linspace(a_bs, L_bs, 10001)
    integrand_bs = (4.0 * np.pi * (r_grid ** 2)) * (1.0 / (r_grid ** 2))
    I_bs_num = np.trapezoid(integrand_bs, r_grid)
    I_bs_exact = 4.0 * np.pi * (L_bs - a_bs)
    I_bs_planck_bound = 4.0 * np.pi * (L_bs - l_P_bs)
    I_bs_macro_bound = 4.0 * np.pi * L_bs

    assert np.isclose(I_bs_num, I_bs_exact, rtol=1e-12), "Ошибка интеграла Био — Савара!"
    assert I_bs_exact <= I_bs_planck_bound + 1e-15 <= I_bs_macro_bound + 1e-15
    print(f"[OK] BiotSavartPlanckCutoff: I_BS(1, 2) = {I_bs_exact:.6f} == 4*pi <= 4*pi*(L - l_P) <= {I_bs_macro_bound:.6f}")
    print("=" * 80)

if __name__ == "__main__":
    verify_lean4_theorems()
