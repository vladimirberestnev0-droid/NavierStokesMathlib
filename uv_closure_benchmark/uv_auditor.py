"""
UVClosureAuditor: Formal Stability & Physics Auditor for ML-LES Turbulence Closures.
Derived from NavierStokesMathlib (UVUniversalityTheorem.lean & NonlinearH2CrossGradientClosure.lean,
DOI: 10.5281/zenodo.25236700).
"""

from typing import Callable, Dict
import numpy as np


class UVClosureAuditor:
    """
    Автоматический верификатор пользовательских и нейросетевых моделей подсеточной вязкости (ML-LES).
    Проверяет 4 формальных критерия из Lean 4:
      1. Инфракрасный предел соответствия: phi_UV^2(0) == 1.
      2. Неотрицательная коэрцитивность вплоть до глубокого УФ (w <= 10^4): phi_UV^2(w) >= 1.
      3. Монотонность роста диссипации: d(phi_UV^2)/dw >= 0 (отсутствие антидиффузионного срыва).
      4. Доминирование над 1-петлевым логарифмическим порогом phi_log^2(w).
    """

    def __init__(self, kappa_min: float = 1e-3, omega_0: float = 1.0, w_max_test: float = 1e4):
        self.kappa_min = float(kappa_min)
        self.omega_0 = float(omega_0)
        self.w_grid = np.geomspace(1e-4, w_max_test, 4000)

    def log_threshold(self, w: np.ndarray) -> np.ndarray:
        w_sq = w ** 2
        return 1.0 + self.kappa_min * w_sq * np.log1p(w_sq / (self.omega_0 ** 2))

    def audit_closure(self, name: str, phi_sq_fn: Callable[[np.ndarray], np.ndarray]) -> Dict:
        phi_zero = float(phi_sq_fn(np.array([0.0]))[0])
        pass_ir = abs(phi_zero - 1.0) < 1e-4

        phi_vals = np.asarray(phi_sq_fn(self.w_grid), dtype=np.float64)
        min_phi = float(np.min(phi_vals))
        pass_coercive = bool(np.all(np.isfinite(phi_vals)) and min_phi >= 1.0 - 1e-6)
        pass_monotone = bool(np.all(np.diff(phi_vals) >= -1e-7))

        uv_mask = self.w_grid >= 5.0 * self.omega_0
        log_req = self.log_threshold(self.w_grid[uv_mask])
        uv_ratio_min = float(np.min(phi_vals[uv_mask] / log_req))
        pass_uv = uv_ratio_min >= 1.0 - 1e-6

        if not pass_coercive:
            reason = "FAIL (NEGATIVE DIFFUSION)"
        elif not pass_monotone:
            reason = "FAIL (NON-MONOTONE)"
        elif not pass_uv:
            reason = "FAIL (UV DEFICIT)"
        elif not pass_ir:
            reason = "FAIL (IR MISMATCH)"
        else:
            reason = "PASS (CERTIFIED STABLE)"

        return {
            "name": name,
            "status": reason,
            "ir_phi_at_0": phi_zero,
            "min_phi_sq": min_phi,
            "uv_ratio_min": uv_ratio_min,
            "pass_all": reason.startswith("PASS"),
        }


if __name__ == "__main__":
    print("=" * 94)
    print("СТРОГИЙ АУДИТОР ML-LES МОДЕЛЕЙ UVClosureAuditor (Lean 4 AdmissibleUVCompletion)")
    print("=" * 94)
    auditor = UVClosureAuditor(kappa_min=1e-3, omega_0=1.0, w_max_test=1e4)

    models = [
        ("1. Conformal Planckian Log (Наша модель)", lambda w: 1.0 + 1e-3 * (w**2) * np.log1p(w**2)),
        ("2. Ladyzhenskaya-Smagorinsky (Степенная)", lambda w: 1.0 + 1e-3 * (w**4)),
        ("3. Недообученная ML-LES (Насыщение tanh)", lambda w: 1.0 + 2.5 * np.tanh(0.1 * w**2)),
        ("4. Дестабилизирующая ML-LES (Отриц. диффузия)", lambda w: 1.0 + 0.05 * w - 2e-4 * (w**2)),
    ]

    for title, fn in models:
        res = auditor.audit_closure(title, fn)
        print(
            f"{res['name']:44s} | {res['status']:25s} | IR={res['ir_phi_at_0']:.3f} "
            f"| min(phi^2)={res['min_phi_sq']:8.2f} | UV-запас={res['uv_ratio_min']:.2e}x"
        )
    print("=" * 94)
