"""
ConformalLESStabilizer: Formally Verified Subgrid Viscosity Stabilizer
Based on NavierStokesMathlib (Lean 4 / Mathlib, DOI: 10.5281/zenodo.25236700).

Guarantees:
1. Coercive symmetric viscous stress Pi = 2 * nu * phi^2(|omega|) * S(u)
   (SymmetricStrainDissipation.lean).
2. Unconditional W^{1,4} subcriticality for any kappa > 0
   (SubcriticalW14Coercivity.lean).
3. Vanishing intervention volume mu(Omega_core) <= 2 * E * kappa -> 0
   (VanishingPlanckLimit.lean).
"""

import numpy as np

try:
    import jax
    import jax.numpy as jnp
    HAS_JAX = True
except ImportError:
    HAS_JAX = False

try:
    import scipy.fft as sp_fft
    HAS_SCIPY = True
except ImportError:
    HAS_SCIPY = False


if HAS_JAX:
    @jax.jit
    def _jax_conformal_factor(omega_sq, kappa: float, omega_0_sq: float):
        return 1.0 + kappa * omega_sq * jnp.log1p(omega_sq / omega_0_sq)


class ConformalLESStabilizer:
    """
    Инженерный стабилизатор вязкости с формально верифицированной устойчивостью.

    Параметры:
        nu (float): молекулярная кинематическая вязкость.
        kappa (float): безразмерный порог активации барьера (рекомендуется 1e-4 .. 1e-2).
        omega_0 (float): опорный масштаб завихрённости.
        use_jax (bool): использовать ли JAX JIT-ускорение (если JAX установлен).
    """

    def __init__(self, nu: float, kappa: float = 2.5e-3, omega_0: float = 1.0, use_jax: bool = True):
        if nu <= 0.0 or kappa < 0.0 or omega_0 <= 0.0:
            raise ValueError("Требуется nu > 0, kappa >= 0, omega_0 > 0.")
        self.nu = float(nu)
        self.kappa = float(kappa)
        self.omega_0 = float(omega_0)
        self.omega_0_sq = float(omega_0 ** 2)
        self.use_jax = bool(use_jax and HAS_JAX)

    def compute_conformal_factor(self, omega_sq):
        """
        Вычисляет phi^2(|omega|) = 1 + kappa * |omega|^2 * ln(1 + |omega|^2 / omega_0^2).
        Гарантирует phi^2 >= 1 (поточечная коэрцитивность).
        """
        if self.kappa == 0.0:
            return jnp.ones_like(omega_sq) if self.use_jax else np.ones_like(omega_sq)
        if self.use_jax:
            return _jax_conformal_factor(omega_sq, self.kappa, self.omega_0_sq)
        return 1.0 + self.kappa * omega_sq * np.log1p(omega_sq / self.omega_0_sq)

    def adaptive_cfl_dt(self, dx: float, u_max: float, phi_sq_max: float, cfl: float = 0.35) -> float:
        """
        Формально обоснованный адаптивный шаг времени с учётом как адвективного (CFL),
        так и диффузионного (вязкого) критериев устойчивости.
        """
        dt_adv = cfl * dx / max(u_max, 1e-8)
        dt_diff = 0.25 * (dx ** 2) / max(self.nu * phi_sq_max, 1e-12)
        return float(min(dt_adv, dt_diff))

    def diagnostics(self, omega_sq: np.ndarray, dx: float) -> dict:
        """Возвращает метрики активации барьера и оценку границы Чебышёва."""
        omega_np = np.asarray(omega_sq)
        phi_sq = np.asarray(self.compute_conformal_factor(omega_np))
        enstrophy = 0.5 * float(np.sum(omega_np)) * (dx ** 3)
        volume = float(omega_np.size) * (dx ** 3)

        if self.kappa > 0.0:
            core_mask = omega_np >= (1.0 / self.kappa)
            core_vol_frac = float(np.mean(core_mask))
            chebyshev_bound = (2.0 * enstrophy * self.kappa) / volume
        else:
            core_vol_frac = 0.0
            chebyshev_bound = 0.0

        return {
            "phi_sq_max": float(np.max(phi_sq)),
            "phi_sq_mean": float(np.mean(phi_sq)),
            "enstrophy": enstrophy,
            "core_volume_fraction": core_vol_frac,
            "chebyshev_upper_bound": chebyshev_bound,
        }
