"""
gw_echo_bayes: Phase-Invariant Rice-Likelihood Bayesian Framework for Gravitational Wave Echoes.
Based on NavierStokesMathlib (Lean 4 / Mathlib, DOI: 10.5281/zenodo.25236700).
"""

import sys
import pathlib
from typing import Callable, List, Dict
import numpy as np
from scipy.special import logsumexp
from scipy.stats import chi2, rice

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

G = 6.67430e-11
C = 2.99792458e8
M_SUN = 1.98847e30
M_PLANCK = 2.176434e-8


def wald_kss_reflectivity(f_hz: np.ndarray, M_f_solar: float, chi_f: float, alpha: float, R0: float) -> np.ndarray:
    """Канонический диссипативный закон отражения Вальда — КСС."""
    M_kg = M_f_solar * M_SUN
    t_g = G * M_kg / (C ** 3)
    gamma_base = (16.0 * np.pi / 3.0) * np.log(M_kg / M_PLANCK)
    omega = 2.0 * np.pi * f_hz * t_g
    return R0 * np.exp(-alpha * gamma_base * (omega ** 2))


class RiceEchoBayesianAnalyzer:
    """
    Универсальный байесовский анализатор моделей квантовых горизонтов
    по ансамблю слияний чёрных дыр на точном распределении Райса.
    """

    def __init__(
        self,
        events: List[Dict],
        reflectivity_fn: Callable = wald_kss_reflectivity,
        f_min: float = 25.0,
        f_max: float = 160.0,
    ):
        self.events = events
        self.reflectivity_fn = reflectivity_fn
        self.freqs = np.linspace(f_min, f_max, 64)
        f0 = 75.0
        psd_shape = (f0 / self.freqs) ** 4 + 2.0 * (self.freqs / f0) ** 2 + 1.0
        self.weights = (1.0 / psd_shape) / np.sum(1.0 / psd_shape)

    def band_rms_signal(self, M_f: float, chi_f: float, alpha: float, R0: float) -> float:
        r_f = self.reflectivity_fn(self.freqs, M_f, chi_f, alpha, R0)
        return float(np.sqrt(np.sum((r_f ** 2) * self.weights)))

    def evaluate_grid(self, alpha_grid: np.ndarray, R0_grid: np.ndarray) -> Dict:
        log_L = np.zeros_like(alpha_grid, dtype=np.float64)
        for ev in self.events:
            M_f = float(ev["M_f"])
            chi_f = float(ev.get("chi_f", 0.7))
            R_obs = float(ev["R_obs"])
            sigma_n = float(ev.get("R_bg", 0.0668)) / np.sqrt(np.pi / 2.0)

            for i in range(alpha_grid.shape[0]):
                for j in range(alpha_grid.shape[1]):
                    r_sig = self.band_rms_signal(M_f, chi_f, alpha_grid[i, j], R0_grid[i, j])
                    log_L[i, j] += rice.logpdf(R_obs, b=r_sig / sigma_n, scale=sigma_n)

        alpha_vals = alpha_grid[:, 0]
        R0_vals = R0_grid[0, :]
        r0_mask = R0_vals >= 0.1
        dR0 = R0_vals[1] - R0_vals[0]

        log_Z_GR = float(log_L[0, 0])
        log_Z_mirror = float(logsumexp(log_L[0, r0_mask]) + np.log(dR0) - np.log(0.9))
        idx_a1 = int(np.argmin(np.abs(alpha_vals - 1.0)))
        log_Z_model = float(logsumexp(log_L[idx_a1, r0_mask]) + np.log(dR0) - np.log(0.9))

        dchi2_R1 = -2.0 * (log_L[:, -1] - np.max(log_L))
        allowed = alpha_vals[dchi2_R1 <= chi2.ppf(0.95, df=1)]
        alpha_min_95 = float(allowed[0]) if len(allowed) > 0 else float("nan")

        return {
            "log_L": log_L,
            "ln_B_vs_mirror": log_Z_model - log_Z_mirror,
            "ln_B_vs_GR": log_Z_model - log_Z_GR,
            "alpha_min_95_at_R1": alpha_min_95,
        }


def run_cli_demo():
    from simulations.bayesian_echo_constraints import load_stacking_results
    events = load_stacking_results()
    analyzer = RiceEchoBayesianAnalyzer(events)
    A, R = np.meshgrid(np.linspace(0.0, 2.5, 100), np.linspace(0.0, 1.0, 80), indexing="ij")
    res = analyzer.evaluate_grid(A, R)
    print("=" * 76)
    print(f"GW-ECHO-BAYES CLI DEMO (N = {len(events)} слияний Керра из каталогов GWTC)")
    print("=" * 76)
    print(f"ln B (Model alpha=1 vs Mirror alpha=0) : {res['ln_B_vs_mirror']:+.2f}")
    print(f"ln B (Model alpha=1 vs GR R0=0)        : {res['ln_B_vs_GR']:+.2f}")
    print(f"Нижний предел при R0=1 (95% CL)        : alpha >= {res['alpha_min_95_at_R1']:.3f}")
    print("=" * 76)


if __name__ == "__main__":
    run_cli_demo()
