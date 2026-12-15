import os
import sys
import time
import pathlib
import numpy as np
import matplotlib.pyplot as plt

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from cfd_stabilizer import ConformalLESStabilizer, HAS_SCIPY

if HAS_SCIPY:
    import scipy.fft as fft_mod
    def rfftn_fast(a, axes):
        return fft_mod.rfftn(a, axes=axes, workers=-1)
    def irfftn_fast(a, s, axes):
        return fft_mod.irfftn(a, s=s, axes=axes, workers=-1)
else:
    def rfftn_fast(a, axes):
        return np.fft.rfftn(a, axes=axes)
    def irfftn_fast(a, s, axes):
        return np.fft.irfftn(a, s=s, axes=axes)


def run_three_way_benchmark(N: int = 64, Re: float = 50000.0, t_end: float = 3.0):
    os.makedirs("figures", exist_ok=True)
    L = 2.0 * np.pi
    dx = L / N
    nu = 1.0 / Re
    Cs = 0.17

    # Размерно-согласованная калибровка LES: [nu * kappa] = [dx^2]
    C_conf = 0.06
    omega_0 = 2.0
    kappa_les = ((C_conf * dx) ** 2) / nu

    x = np.linspace(0, L, N, endpoint=False)
    X, Y, Z = np.meshgrid(x, x, x, indexing="ij")

    kx_raw = np.fft.fftfreq(N, d=1.0 / N)
    ky_raw = np.fft.fftfreq(N, d=1.0 / N)
    kz_raw = np.fft.rfftfreq(N, d=1.0 / N)

    kx_d = np.where(np.abs(kx_raw) == N // 2, 0.0, kx_raw)[:, None, None]
    ky_d = np.where(np.abs(ky_raw) == N // 2, 0.0, ky_raw)[None, :, None]
    kz_d = np.where(np.abs(kz_raw) == N // 2, 0.0, kz_raw)[None, None, :]
    ks_deriv = [kx_d, ky_d, kz_d]

    kx = kx_raw[:, None, None]
    ky = ky_raw[None, :, None]
    kz = kz_raw[None, None, :]
    k_sq = kx**2 + ky**2 + kz**2
    k_sq_safe = np.where(k_sq == 0, 1.0, k_sq)

    # Маска деалиасинга 2/3 Орзага
    k_cut = N // 3
    dealias_mask = (np.abs(kx) < k_cut) & (np.abs(ky) < k_cut) & (np.abs(kz) < k_cut)

    def project_leray(uh):
        uh *= dealias_mask
        k_dot_u = kx * uh[0] + ky * uh[1] + kz * uh[2]
        uh[0] -= kx * k_dot_u / k_sq_safe
        uh[1] -= ky * k_dot_u / k_sq_safe
        uh[2] -= kz * k_dot_u / k_sq_safe
        uh[:, 0, 0, 0] = 0.0
        return uh

    # Высокоэнергетический вихревой каскад (U0 = 2.5)
    U0 = 2.5
    u0 = np.zeros((3, N, N, N), dtype=np.float64)
    u0[0] = U0 * (np.sin(X) * np.cos(Y) * np.cos(Z) + 0.35 * np.sin(4 * X) * np.cos(4 * Y))
    u0[1] = U0 * (-np.cos(X) * np.sin(Y) * np.cos(Z) - 0.35 * np.cos(4 * X) * np.sin(4 * Y))
    u0[2] = U0 * (0.25 * np.sin(3 * Z) * np.cos(3 * X))

    def simulate(mode: str, kappa_val: float = 0.0):
        stab = ConformalLESStabilizer(nu=nu, kappa=kappa_val, omega_0=omega_0)
        uh = project_leray(rfftn_fast(u0, axes=(1, 2, 3)))

        def rhs(u_hat):
            u = irfftn_fast(u_hat, s=(N, N, N), axes=(1, 2, 3))
            grad_hat = np.empty((3, 3) + u_hat.shape[1:], dtype=np.complex128)
            for i in range(3):
                for j in range(3):
                    grad_hat[i, j] = 1j * ks_deriv[j] * u_hat[i]
            grad_u = irfftn_fast(grad_hat, s=(N, N, N), axes=(2, 3, 4))

            conv = -np.einsum("jxyz,ijxyz->ixyz", u, grad_u)

            ox = grad_u[2, 1] - grad_u[1, 2]
            oy = grad_u[0, 2] - grad_u[2, 0]
            oz = grad_u[1, 0] - grad_u[0, 1]
            omega_sq = ox**2 + oy**2 + oz**2

            S_ij = 0.5 * (grad_u + np.swapaxes(grad_u, 0, 1))
            S_norm_sq = np.sum(S_ij**2, axis=(0, 1))

            if mode == "conformal":
                phi_sq = np.asarray(stab.compute_conformal_factor(omega_sq))
            elif mode == "smagorinsky":
                nu_sgs = ((Cs * dx) ** 2) * np.sqrt(2.0 * S_norm_sq)
                phi_sq = 1.0 + nu_sgs / nu
            else:
                phi_sq = np.ones_like(omega_sq)

            Pi_ij = (2.0 * nu * phi_sq)[None, None, ...] * S_ij
            Pi_hat = rfftn_fast(Pi_ij, axes=(2, 3, 4)) * dealias_mask[None, None, ...]
            div_Pi_hat = 1j * (
                kx_d[None, ...] * Pi_hat[:, 0]
                + ky_d[None, ...] * Pi_hat[:, 1]
                + kz_d[None, ...] * Pi_hat[:, 2]
            )

            rhs_hat = rfftn_fast(conv, axes=(1, 2, 3)) + div_Pi_hat
            ekin = 0.5 * float(np.mean(np.sum(u**2, axis=0)))
            return project_leray(rhs_hat), omega_sq, phi_sq, float(np.max(np.abs(u))), ekin

        t = 0.0
        ht, h_omax, h_ekin = [], [], []
        status = "STABLE"

        while t < t_end:
            k1, omega_sq, phi_sq, u_max, ekin = rhs(uh)
            if not np.isfinite(u_max) or u_max > 500.0:
                status = f"BLOW-UP at t={t:.2f}"
                break

            dt = stab.adaptive_cfl_dt(dx, u_max, float(np.max(phi_sq)), cfl=0.35)
            if dt < 1e-5:
                status = f"STIFF-STOP at t={t:.2f}"
                break
            dt = min(dt, t_end - t)

            ht.append(t)
            h_omax.append(float(np.sqrt(np.max(omega_sq))))
            h_ekin.append(ekin)

            k2, _, _, _, _ = rhs(uh + 0.5 * dt * k1)
            k3, _, _, _, _ = rhs(uh + 0.5 * dt * k2)
            k4, _, _, _, _ = rhs(uh + dt * k3)
            uh = uh + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
            t += dt

        return {"status": status, "t": np.array(ht), "omega_max": np.array(h_omax), "ekin": np.array(h_ekin)}

    print("=" * 90)
    print(f"THREE-WAY CFD BENCHMARK (Re = {Re:.0f}, U0 = {U0}, grid {N}^3, t_end = {t_end}, kappa_LES = {kappa_les:.2f})")
    print("=" * 90)

    t0 = time.time()
    r_none = simulate("none", 0.0)
    print(f"1. Unregularized (kappa = 0)        : {r_none['status']:18s} | max|w|={np.max(r_none['omega_max']):8.2f} ({time.time()-t0:.1f}s)")

    t1 = time.time()
    r_smag = simulate("smagorinsky")
    print(f"2. Standard Smagorinsky (Cs = 0.17) : {r_smag['status']:18s} | E_kin(T)={r_smag['ekin'][-1]:.5f} ({time.time()-t1:.1f}s)")

    t2 = time.time()
    r_conf = simulate("conformal", kappa_les)
    gain_pct = 100.0 * (r_conf["ekin"][-1] - r_smag["ekin"][-1]) / r_smag["ekin"][-1]
    print(f"3. ConformalLESStabilizer (LES)     : {r_conf['status']:18s} | E_kin(T)={r_conf['ekin'][-1]:.5f} ({gain_pct:+.1f}% E_kin vs Smag) ({time.time()-t2:.1f}s)")
    print("=" * 90)

    fig, axes = plt.subplots(1, 2, figsize=(12.0, 4.6), dpi=300)

    axes[0].plot(r_none["t"], r_none["omega_max"], "r--", lw=1.8, label=f"No model ({r_none['status']})")
    axes[0].plot(r_smag["t"], r_smag["omega_max"], color="#ff7f0e", linestyle="-.", lw=1.9, label="Standard Smagorinsky ($C_S=0.17$)")
    axes[0].plot(r_conf["t"], r_conf["omega_max"], "b-", lw=2.2, label=rf"ConformalLES ($C_{{\mathrm{{conf}}}}={C_conf}$)")
    axes[0].set_title(f"Blow-up protection on coarse grid ($Re={Re:.0f}$, ${N}^3$)")
    axes[0].set_xlabel("Time $t$")
    axes[0].set_ylabel(r"Peak vorticity $\|\boldsymbol{\omega}\|_{L^\infty}$")
    axes[0].set_yscale("log")
    axes[0].grid(True, which="both", linestyle="--", alpha=0.4)
    axes[0].legend(fontsize=8.5)

    axes[1].plot(r_none["t"], r_none["ekin"], "r--", lw=1.5, alpha=0.7, label=f"No model ({r_none['status']})")
    axes[1].plot(r_smag["t"], r_smag["ekin"], color="#ff7f0e", linestyle="-.", lw=1.9, label="Standard Smagorinsky (over-dissipative)")
    axes[1].plot(r_conf["t"], r_conf["ekin"], "b-", lw=2.2, label=f"ConformalLES ({gain_pct:+.1f}% energy vs Smag)")
    axes[1].set_title("Vortex kinetic energy preservation $E_{\\mathrm{kin}}(t)$")
    axes[1].set_xlabel("Time $t$")
    axes[1].set_ylabel(r"Kinetic energy $E_{\mathrm{kin}}(t)$")
    axes[1].grid(True, linestyle="--", alpha=0.4)
    axes[1].legend(fontsize=8.5)

    plt.tight_layout()
    plt.savefig("figures/cfd_stabilizer_crash_test.png")
    print("Saved plot: figures/cfd_stabilizer_crash_test.png")


if __name__ == "__main__":
    run_three_way_benchmark()
