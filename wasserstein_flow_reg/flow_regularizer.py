"""
WassersteinFlowRegularizer: W^{1,4}-Coercive Trajectory Regularizer for Flow Matching & CNFs.
Supports both PyTorch (with autograd) and NumPy backends in arbitrary dimension d >= 2.
Derived from NavierStokesMathlib (SubcriticalW14Coercivity.lean, DOI: 10.5281/zenodo.25236700).
"""

import numpy as np

try:
    import torch
    HAS_TORCH = True
except ImportError:
    HAS_TORCH = False


class WassersteinFlowRegularizer:
    """
    Геометрический регуляризатор векторного поля скоростей v_theta(t, x) в произвольной
    размерности d >= 2 (Flow Matching / Continuous Normalizing Flows).
    Контролирует как вихревой сдвиг (антисимметричная часть Omega), так и лобовое
    схлопывание траекторий (симметричная часть деформаций S).
    """

    def __init__(self, kappa: float = 5e-3, omega_0: float = 1.0, lambda_reg: float = 1e-2):
        self.kappa = float(kappa)
        self.omega_0_sq = float(omega_0 ** 2)
        self.lambda_reg = float(lambda_reg)

    def compute_penalty(self, jacobian_v):
        """
        jacobian_v: тензор пространственных градиентов поля скоростей формы (B, d, d),
                    где J[:, i, j] = dv_i / dx_j (torch.Tensor или np.ndarray).
        """
        if HAS_TORCH and torch.is_tensor(jacobian_v):
            J = jacobian_v
            S = 0.5 * (J + J.transpose(1, 2))
            strain_sq = torch.sum(S ** 2, dim=(1, 2))
            grad_norm_sq = torch.sum(J ** 2, dim=(1, 2))

            phi_sq = 1.0 + self.kappa * grad_norm_sq * torch.log1p(grad_norm_sq / self.omega_0_sq)
            excess_density = (phi_sq - 1.0) * strain_sq
            penalty = self.lambda_reg * torch.mean(excess_density)

            return {
                "flow_reg_loss": penalty,
                "phi_sq_mean": float(torch.mean(phi_sq).detach().cpu()),
                "phi_sq_max": float(torch.max(phi_sq).detach().cpu()),
                "active_shear_fraction": float(torch.mean((phi_sq > 1.05).float()).detach().cpu()),
            }

        J = np.asarray(jacobian_v, dtype=np.float64)
        S = 0.5 * (J + np.swapaxes(J, 1, 2))
        strain_sq = np.sum(S ** 2, axis=(1, 2))
        grad_norm_sq = np.sum(J ** 2, axis=(1, 2))

        phi_sq = 1.0 + self.kappa * grad_norm_sq * np.log1p(grad_norm_sq / self.omega_0_sq)
        excess_density = (phi_sq - 1.0) * strain_sq
        penalty = self.lambda_reg * float(np.mean(excess_density))

        return {
            "flow_reg_loss": penalty,
            "phi_sq_mean": float(np.mean(phi_sq)),
            "phi_sq_max": float(np.max(phi_sq)),
            "active_shear_fraction": float(np.mean(phi_sq > 1.05)),
        }


if __name__ == "__main__":
    print("=" * 88)
    print("ТЕСТ РЕГУЛЯРИЗАТОРА FLOW MATCHING WassersteinFlowRegularizer (d=16, W^{1,4}-Coercivity)")
    print("=" * 88)
    rng = np.random.default_rng(21)
    reg = WassersteinFlowRegularizer(kappa=5e-3, omega_0=1.0, lambda_reg=1e-2)

    # 1. Гладкий 16-мерный латентный поток
    J_smooth = rng.normal(0.0, 0.10, size=(256, 16, 16))
    r_smooth = reg.compute_penalty(J_smooth)

    # 2. Лобовое сжатие / коллапс траекторий (безвихревой диагональный сдвиг)
    J_collapse = rng.normal(0.0, 0.10, size=(256, 16, 16))
    J_collapse[:32, 0, 0] = -12.0
    r_collapse = reg.compute_penalty(J_collapse)

    print(f"1. Гладкий 16D поток            : Loss={r_smooth['flow_reg_loss']:.6f} | mean(phi^2)={r_smooth['phi_sq_mean']:.4f} | активных={r_smooth['active_shear_fraction']*100:.1f}%")
    print(f"2. Схлопывание траекторий (16D) : Loss={r_collapse['flow_reg_loss']:.6f} | max(phi^2) ={r_collapse['phi_sq_max']:.2f} | активных={r_collapse['active_shear_fraction']*100:.1f}%")
    print("=" * 88)
