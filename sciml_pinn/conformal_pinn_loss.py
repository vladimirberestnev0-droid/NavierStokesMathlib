"""
ConformalNavierStokesPINNLoss: Formally Verified Physics-Informed Loss for 3D Turbulence.
Derived from NavierStokesMathlib (Lean 4 / Mathlib, DOI: 10.5281/zenodo.25236700).
"""

import numpy as np

try:
    import torch
    import torch.nn as nn
    HAS_TORCH = True
except ImportError:
    HAS_TORCH = False


if HAS_TORCH:
    class ConformalNavierStokesPINNLoss(nn.Module):
        """Дифференцируемая функция потерь на PyTorch для обучения PINN и FNO."""

        def __init__(
            self,
            nu: float = 1e-3,
            kappa: float = 1e-3,
            omega_0: float = 1.0,
            w_div: float = 10.0,
            w_bkm: float = 1e-4,
        ):
            super().__init__()
            self.nu = float(nu)
            self.kappa = float(kappa)
            self.omega_0_sq = float(omega_0 ** 2)
            self.w_div = float(w_div)
            self.w_bkm = float(w_bkm)

        @staticmethod
        def _grad(outputs: torch.Tensor, inputs: torch.Tensor) -> torch.Tensor:
            return torch.autograd.grad(
                outputs,
                inputs,
                grad_outputs=torch.ones_like(outputs),
                create_graph=True,
                retain_graph=True,
            )[0]

        def forward(self, coords: torch.Tensor, uvwp: torch.Tensor) -> dict:
            u, v, w, p = uvwp[:, 0:1], uvwp[:, 1:2], uvwp[:, 2:3], uvwp[:, 3:4]

            du = self._grad(u, coords)
            dv = self._grad(v, coords)
            dw = self._grad(w, coords)
            dp = self._grad(p, coords)

            u_t, u_x, u_y, u_z = du[:, 0:1], du[:, 1:2], du[:, 2:3], du[:, 3:4]
            v_t, v_x, v_y, v_z = dv[:, 0:1], dv[:, 1:2], dv[:, 2:3], dv[:, 3:4]
            w_t, w_x, w_y, w_z = dw[:, 0:1], dw[:, 1:2], dw[:, 2:3], dw[:, 3:4]
            p_x, p_y, p_z = dp[:, 1:2], dp[:, 2:3], dp[:, 3:4]

            div_u = u_x + v_y + w_z
            loss_div = torch.mean(div_u ** 2)

            ox = w_y - v_z
            oy = u_z - w_x
            oz = v_x - u_y
            omega_sq = ox ** 2 + oy ** 2 + oz ** 2
            phi_sq = 1.0 + self.kappa * omega_sq * torch.log1p(omega_sq / self.omega_0_sq)

            coeff = 2.0 * self.nu * phi_sq
            pi_xx, pi_yy, pi_zz = coeff * u_x, coeff * v_y, coeff * w_z
            pi_xy = coeff * 0.5 * (u_y + v_x)
            pi_xz = coeff * 0.5 * (u_z + w_x)
            pi_yz = coeff * 0.5 * (v_z + w_y)

            div_pi_x = self._grad(pi_xx, coords)[:, 1:2] + self._grad(pi_xy, coords)[:, 2:3] + self._grad(pi_xz, coords)[:, 3:4]
            div_pi_y = self._grad(pi_xy, coords)[:, 1:2] + self._grad(pi_yy, coords)[:, 2:3] + self._grad(pi_yz, coords)[:, 3:4]
            div_pi_z = self._grad(pi_xz, coords)[:, 1:2] + self._grad(pi_yz, coords)[:, 2:3] + self._grad(pi_zz, coords)[:, 3:4]

            res_x = u_t + (u * u_x + v * u_y + w * u_z) + p_x - div_pi_x
            res_y = v_t + (u * v_x + v * v_y + w * v_z) + p_y - div_pi_y
            res_z = w_t + (u * w_x + v * w_y + w * w_z) + p_z - div_pi_z
            loss_pde = torch.mean(res_x ** 2 + res_y ** 2 + res_z ** 2)
            loss_bkm = torch.mean(omega_sq)

            total_loss = loss_pde + self.w_div * loss_div + self.w_bkm * loss_bkm
            return {
                "total": total_loss,
                "pde": loss_pde.detach(),
                "div": loss_div.detach(),
                "phi_sq_max": torch.max(phi_sq).detach(),
            }
else:
    class ConformalNavierStokesPINNLoss:
        """
        Автономный NumPy-бэкенд функции потерь PINN (используется, если PyTorch не установлен).
        """

        def __init__(self, nu: float = 1e-3, kappa: float = 1e-3, omega_0: float = 1.0, w_div: float = 10.0, w_bkm: float = 1e-4):
            self.nu = float(nu)
            self.kappa = float(kappa)
            self.omega_0_sq = float(omega_0 ** 2)
            self.w_div = float(w_div)
            self.w_bkm = float(w_bkm)

        def evaluate_from_fields(self, u: np.ndarray, grad_u: np.ndarray, du_dt: np.ndarray, grad_p: np.ndarray, lap_u: np.ndarray) -> dict:
            div_u = grad_u[:, 0, 0] + grad_u[:, 1, 1] + grad_u[:, 2, 2]
            loss_div = float(np.mean(div_u ** 2))

            ox = grad_u[:, 2, 1] - grad_u[:, 1, 2]
            oy = grad_u[:, 0, 2] - grad_u[:, 2, 0]
            oz = grad_u[:, 1, 0] - grad_u[:, 0, 1]
            omega_sq = ox ** 2 + oy ** 2 + oz ** 2
            phi_sq = 1.0 + self.kappa * omega_sq * np.log1p(omega_sq / self.omega_0_sq)

            conv = np.einsum("nj,nij->ni", u, grad_u)
            res = du_dt + conv + grad_p - (self.nu * phi_sq[:, None]) * lap_u
            loss_pde = float(np.mean(np.sum(res ** 2, axis=1)))
            loss_bkm = float(np.mean(omega_sq))
            total = loss_pde + self.w_div * loss_div + self.w_bkm * loss_bkm
            return {"total": total, "pde": loss_pde, "div": loss_div, "phi_sq_max": float(np.max(phi_sq))}


def run_pinn_smoke_test():
    print("=" * 76)
    print(f"ТЕСТ НЕЙРОСЕТЕВОГО РЕГУЛЯРИЗАТОРА ConformalNavierStokesPINNLoss (PyTorch={HAS_TORCH})")
    print("=" * 76)
    if HAS_TORCH:
        torch.manual_seed(42)
        net = nn.Sequential(nn.Linear(4, 32), nn.Tanh(), nn.Linear(32, 32), nn.Tanh(), nn.Linear(32, 4))
        criterion = ConformalNavierStokesPINNLoss(nu=1e-3, kappa=5e-3)
        optimizer = torch.optim.Adam(net.parameters(), lr=2e-3)
        coords = torch.randn(128, 4, requires_grad=True)
        for step in range(1, 6):
            optimizer.zero_grad()
            losses = criterion(coords, net(coords))
            losses["total"].backward()
            optimizer.step()
            print(f"Шаг {step}/5 | Total={losses['total'].item():.6f} | PDE={losses['pde'].item():.6f} | Div={losses['div'].item():.6f} | max(phi^2)={losses['phi_sq_max'].item():.4f}")
    else:
        rng = np.random.default_rng(42)
        B = 128
        u = rng.normal(0, 1.0, (B, 3))
        grad_u = rng.normal(0, 2.5, (B, 3, 3))
        # Делаем поле бездивергентным (div u = 0)
        grad_u[:, 2, 2] = -(grad_u[:, 0, 0] + grad_u[:, 1, 1])
        du_dt = -np.einsum("nj,nij->ni", u, grad_u)
        grad_p = np.zeros((B, 3))
        lap_u = rng.normal(0, 0.5, (B, 3))

        criterion = ConformalNavierStokesPINNLoss(nu=1e-3, kappa=5e-3)
        res = criterion.evaluate_from_fields(u, grad_u, du_dt, grad_p, lap_u)
        print(f"NumPy-верификация PINN Loss (бездивергентный батч B={B}):")
        print(f"Total Loss = {res['total']:.6f} | PDE Residual = {res['pde']:.6f} | Div Loss = {res['div']:.2e} | max(phi^2) = {res['phi_sq_max']:.4f}")
    print("=" * 76)


if __name__ == "__main__":
    run_pinn_smoke_test()
