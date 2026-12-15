"""
WassersteinFlowRegularizer: W^{1,4}-Coercive Trajectory Regularizer for Flow Matching & CNFs.
Derived from NavierStokesMathlib (SubcriticalW14Coercivity.lean, DOI: 10.5281/zenodo.25236700).
"""

import numpy as np

class WassersteinFlowRegularizer:
    """
    Неинвазивный геометрический регуляризатор векторного поля скоростей v_theta(t, x)
    в генеративных моделях Flow Matching / Continuous Normalizing Flows:
      - В разреженных областях (||curl v|| << omega_0) множитель phi^2 ~ 1 (не мешает обучению).
      - В зонах резкого сдвига и пересечения траекторий вводит квартично-логарифмический штраф
        W^{1,4}, запрещая схлопывание якобиана и выпрямляя траектории генерации.
    """

    def __init__(self, kappa: float = 5e-3, omega_0: float = 1.0, lambda_reg: float = 1e-2):
        self.kappa = float(kappa)
        self.omega_0_sq = float(omega_0 ** 2)
        self.lambda_reg = float(lambda_reg)

    def compute_penalty(self, jacobian_v: np.ndarray) -> dict:
        """
        jacobian_v: тензор пространственных градиентов поля скоростей формы (B, 3, 3),
                    где J[:, i, j] = dv_i / dx_j.
        """
        J = np.asarray(jacobian_v, dtype=np.float64)
        # Симметричная часть S (растяжение/сдвиг) и антисимметричная роторная часть omega
        S = 0.5 * (J + np.swapaxes(J, 1, 2))
        strain_sq = np.sum(S ** 2, axis=(1, 2))

        ox = J[:, 2, 1] - J[:, 1, 2]
        oy = J[:, 0, 2] - J[:, 2, 0]
        oz = J[:, 1, 0] - J[:, 0, 1]
        vort_sq = ox ** 2 + oy ** 2 + oz ** 2

        phi_sq = 1.0 + self.kappa * vort_sq * np.log1p(vort_sq / self.omega_0_sq)
        # Избыточная плотность диссипации сверх стандартного L2-штрафа (phi^2 - 1) * ||S||_F^2
        excess_density = (phi_sq - 1.0) * strain_sq
        penalty = self.lambda_reg * float(np.mean(excess_density))

        return {
            "flow_reg_loss": penalty,
            "phi_sq_mean": float(np.mean(phi_sq)),
            "phi_sq_max": float(np.max(phi_sq)),
            "active_shear_fraction": float(np.mean(phi_sq > 1.05)),
        }

if __name__ == "__main__":
    print("=" * 84)
    print("ТЕСТ РЕГУЛЯРИЗАТОРА FLOW MATCHING WassersteinFlowRegularizer (W^{1,4}-Coercivity)")
    print("=" * 84)
    rng = np.random.default_rng(21)
    reg = WassersteinFlowRegularizer(kappa=5e-3, omega_0=1.0, lambda_reg=1e-2)

    # 1. Гладкое латентное пространство (почти прямые траектории)
    J_smooth = rng.normal(0.0, 0.25, size=(256, 3, 3))
    r_smooth = reg.compute_penalty(J_smooth)

    # 2. Зона коллапса / пересечения траекторий на мультимодальном распределении
    J_tangled = rng.normal(0.0, 0.25, size=(256, 3, 3))
    J_tangled[:32] += rng.normal(0.0, 6.0, size=(32, 3, 3))
    r_tangled = reg.compute_penalty(J_tangled)

    print(f"1. Гладкий поток (нет пересечений) : Loss={r_smooth['flow_reg_loss']:.6f} | mean(phi^2)={r_smooth['phi_sq_mean']:.4f} | активных точек={r_smooth['active_shear_fraction']*100:.1f}%")
    print(f"2. Спутанные траектории (сдвиг)    : Loss={r_tangled['flow_reg_loss']:.6f} | max(phi^2) ={r_tangled['phi_sq_max']:.2f} | активных точек={r_tangled['active_shear_fraction']*100:.1f}%")
    print("=" * 84)
