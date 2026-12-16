import os
import time
import numpy as np
import scipy.fft as sfft
import matplotlib.pyplot as plt

os.makedirs("figures", exist_ok=True)
os.makedirs("data_cache", exist_ok=True)


def make_spectral_operators(N, L=2.0 * np.pi):
    dx = L / N
    k_xy = sfft.fftfreq(N, d=dx / (2.0 * np.pi))
    k_z = sfft.rfftfreq(N, d=dx / (2.0 * np.pi))
    KX, KY, KZ = np.meshgrid(k_xy, k_xy, k_z, indexing="ij")
    K_vec = np.array([KX, KY, KZ])
    K2 = KX**2 + KY**2 + KZ**2
    K2_safe = np.where(K2 == 0.0, 1.0, K2)

    k_cut = N / 3.0
    k_max_sq = 3.0 * (k_cut**2)
    dealias = ((np.abs(KX) < k_cut) & (np.abs(KY) < k_cut) & (np.abs(KZ) < k_cut)).astype(np.float64)

    weights = np.full_like(K2, 2.0)
    weights[:, :, 0] = 1.0
    if N % 2 == 0:
        weights[:, :, -1] = 1.0

    def rfft3(f):
        return sfft.rfftn(f, axes=(-3, -2, -1), workers=-1)

    def irfft3(fh):
        return sfft.irfftn(fh, s=(N, N, N), axes=(-3, -2, -1), workers=-1)

    def curl_hat(uh):
        return np.array([
            1j * (KY * uh[2] - KZ * uh[1]),
            1j * (KZ * uh[0] - KX * uh[2]),
            1j * (KX * uh[1] - KY * uh[0]),
        ])

    def leray_project(fh):
        k_dot_f = KX * fh[0] + KY * fh[1] + KZ * fh[2]
        p_hat = k_dot_f / K2_safe
        p_hat[0, 0, 0] = 0.0
        return (fh - K_vec * p_hat) * dealias

    return {
        "N": N, "L": L, "dx": dx, "vol": L**3,
        "KX": KX, "KY": KY, "KZ": KZ, "K_vec": K_vec,
        "K2": K2, "K2_safe": K2_safe, "k_cut": k_cut, "k_max_sq": k_max_sq,
        "dealias": dealias, "weights": weights,
        "rfft3": rfft3, "irfft3": irfft3,
        "curl_hat": curl_hat, "leray_project": leray_project,
    }


def generate_initial_turbulence(ops):
    """Начальное поле сталкивающихся антипараллельных вихревых трубок."""
    N, L = ops["N"], ops["L"]
    x = np.linspace(0.0, L, N, endpoint=False)
    X, Y, Z = np.meshgrid(x, x, x, indexing="ij")

    y1 = np.pi - 0.45 + 0.16 * np.cos(X)
    y2 = np.pi + 0.45 - 0.16 * np.cos(X)
    z0 = np.pi
    r1_sq = (Y - y1) ** 2 + (Z - z0) ** 2
    r2_sq = (Y - y2) ** 2 + (Z - z0) ** 2
    sigma = 0.28
    Gamma = 24.0
    e1 = np.exp(-r1_sq / sigma**2)
    e2 = np.exp(-r2_sq / sigma**2)

    wx = Gamma * (e1 - e2)
    wy = -0.16 * np.sin(X) * Gamma * (e1 + e2)
    wz = np.zeros_like(wx)
    w_hat = ops["rfft3"](np.array([wx, wy, wz])) * ops["dealias"]
    u_hat = ops["curl_hat"](w_hat) / ops["K2_safe"]
    u_hat[:, 0, 0, 0] = 0.0
    return ops["leray_project"](u_hat)


def run_apriori_test(ops, u_hat_ref, nu_ref):
    """Часть 1: Априорный тест локального подсеточного переноса энергии -tau_ij * S_ij."""
    N, dx = ops["N"], ops["dx"]
    sigma_filt = 1.5 * dx
    G_filt = np.exp(-0.5 * ops["K2"] * (sigma_filt**2))

    def filt(f):
        return ops["irfft3"](ops["rfft3"](f) * G_filt)

    u_dns = ops["irfft3"](u_hat_ref)
    u_bar_hat = u_hat_ref * G_filt
    u_bar = ops["irfft3"](u_bar_hat)

    grad_u_hat = 1j * ops["K_vec"][:, None] * u_bar_hat[None, :]
    g_bar = ops["irfft3"](grad_u_hat)
    S = 0.5 * (g_bar + np.swapaxes(g_bar, 0, 1))
    S_norm_sq = np.sum(S**2, axis=(0, 1))

    omega_bar = ops["irfft3"](ops["curl_hat"](u_bar_hat))
    om_sq = np.sum(omega_bar**2, axis=0)
    omega0_sq = float(np.mean(om_sq))
    x_norm = om_sq / max(omega0_sq, 1e-12)

    pi_sgs = np.zeros((N, N, N))
    for i in range(3):
        for j in range(3):
            tau_ij = filt(u_dns[i] * u_dns[j]) - u_bar[i] * u_bar[j]
            pi_sgs -= tau_ij * S[i, j]

    pi_mol = 2.0 * nu_ref * S_norm_sq
    pi_tot_dns = pi_mol + pi_sgs
    mean_sgs = float(np.mean(np.maximum(pi_sgs, 0.0)))

    raw_b2 = om_sq * np.log1p(x_norm) * S_norm_sq
    k_b2 = mean_sgs / (2.0 * nu_ref * max(float(np.mean(raw_b2)), 1e-15))
    pi_b2 = 2.0 * nu_ref * (1.0 + k_b2 * om_sq * np.log1p(x_norm)) * S_norm_sq

    raw_sm = S_norm_sq**1.5
    c_sm = mean_sgs / max(float(np.mean(raw_sm)), 1e-15)
    pi_sm = pi_mol + c_sm * raw_sm

    raw_b0 = omega0_sq * np.log1p(x_norm) * S_norm_sq
    k_b0 = mean_sgs / (2.0 * nu_ref * max(float(np.mean(raw_b0)), 1e-15))
    pi_b0 = 2.0 * nu_ref * (1.0 + k_b0 * omega0_sq * np.log1p(x_norm)) * S_norm_sq

    core = om_sq >= np.percentile(om_sq, 95)
    return {
        "r_b0": float(np.corrcoef(pi_tot_dns[core], pi_b0[core])[0, 1]),
        "r_b2": float(np.corrcoef(pi_tot_dns[core], pi_b2[core])[0, 1]),
        "r_sm": float(np.corrcoef(pi_tot_dns[core], pi_sm[core])[0, 1]),
    }
def integrate_ns(ops, u_hat_init, nu, kappa, mode, t_max=0.55):
    """Часть 2: Апостериорное интегрирование 3D УЧП Навье — Стокса (RK4)."""
    N, k_cut, k_max_sq = ops["N"], ops["k_cut"], ops["k_max_sq"]
    omega_init = ops["irfft3"](ops["curl_hat"](u_hat_init))
    omega0_sq = float(np.mean(np.sum(omega_init**2, axis=0)))

    def phi_sq_fn(om_sq):
        if mode == "dns" or kappa == 0.0:
            return 1.0
        x_norm = om_sq / omega0_sq
        if mode == "beta0":
            return 1.0 + kappa * omega0_sq * np.log1p(x_norm)
        elif mode == "beta2":
            return 1.0 + kappa * om_sq * np.log1p(x_norm)
        elif mode == "smag4":
            return 1.0 + kappa * om_sq * (1.0 + x_norm)
        raise ValueError(mode)

    def rhs(uh):
        u = ops["irfft3"](uh)
        omega = ops["irfft3"](ops["curl_hat"](uh))
        cross = np.array([
            u[1] * omega[2] - u[2] * omega[1],
            u[2] * omega[0] - u[0] * omega[2],
            u[0] * omega[1] - u[1] * omega[0],
        ])
        rh = ops["rfft3"](cross)
        u_max = float(np.max(np.abs(u)))

        if mode != "dns" and kappa > 0.0:
            om_sq = omega[0]**2 + omega[1]**2 + omega[2]**2
            phi_sq = phi_sq_fn(om_sq)
            phi_max = float(np.max(phi_sq))

            gu = ops["irfft3"](1j * ops["K_vec"][:, None] * uh[None, :])
            S00 = 2.0 * nu * phi_sq * gu[0, 0]
            S11 = 2.0 * nu * phi_sq * gu[1, 1]
            S22 = 2.0 * nu * phi_sq * gu[2, 2]
            S01 = nu * phi_sq * (gu[0, 1] + gu[1, 0])
            S02 = nu * phi_sq * (gu[0, 2] + gu[2, 0])
            S12 = nu * phi_sq * (gu[1, 2] + gu[2, 1])

            th = ops["rfft3"](np.array([S00, S11, S22, S01, S02, S12]))
            KX, KY, KZ = ops["KX"], ops["KY"], ops["KZ"]
            rh[0] += 1j * (KX * th[0] + KY * th[3] + KZ * th[4])
            rh[1] += 1j * (KX * th[3] + KY * th[1] + KZ * th[5])
            rh[2] += 1j * (KX * th[4] + KY * th[5] + KZ * th[2])
        else:
            phi_max = 1.0
            rh -= nu * ops["K2"] * uh

        return ops["leray_project"](rh), u_max, phi_max

    uh = u_hat_init.copy()
    t_cur = 0.0
    wmax_peak = 0.0

    while t_cur < t_max - 1e-12:
        k1, u_max, phi_max = rhs(uh)
        omega = ops["irfft3"](ops["curl_hat"](uh))
        wmax_peak = max(wmax_peak, float(np.sqrt(np.max(np.sum(omega**2, axis=0)))))

        dt_adv = 0.45 / max(u_max * k_cut, 1e-8)
        dt_diff = 0.65 / max(nu * phi_max * k_max_sq, 1e-8)
        dt = min(max(min(dt_adv, dt_diff), 0.0015), 0.005, t_max - t_cur)

        k2, _, _ = rhs(uh + 0.5 * dt * k1)
        k3, _, _ = rhs(uh + 0.5 * dt * k2)
        k4, _, _ = rhs(uh + dt * k3)
        uh = uh + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        t_cur += dt

    omega_fin = ops["irfft3"](ops["curl_hat"](uh))
    om_mag = np.sqrt(np.sum(omega_fin**2, axis=0))
    wmax_peak = max(wmax_peak, float(np.max(om_mag)))

    wx = omega_fin[0]
    kurtosis = float(np.mean(wx**4) / (np.mean(wx**2) ** 2))

    ek_3d = 0.5 * ops["weights"] * np.sum(np.abs(uh) ** 2, axis=0) / (N**6)
    kmag = np.sqrt(ops["K2"])
    kbins = np.arange(1, int(k_cut))
    spec = np.array([np.sum(ek_3d[(kmag >= k - 0.5) & (kmag < k + 0.5)]) for k in kbins])

    return {
        "u_hat": uh,
        "wmax_peak": wmax_peak,
        "kurtosis": kurtosis,
        "kbins": kbins,
        "spec": spec,
        "om_mag": om_mag,
    }


def main():
    t0 = time.time()
    N = 48
    nu_val = 3e-4
    kappa_val = 0.004
    ops = make_spectral_operators(N)
    u_hat0 = generate_initial_turbulence(ops)

    print("Запуск комплексного (априорного + апостериорного) бенчмарка 3D турбулентности...")
    res_dns = integrate_ns(ops, u_hat0, nu_val, 0.0, "dns", t_max=0.55)
    res_b0 = integrate_ns(ops, u_hat0, nu_val, kappa_val, "beta0", t_max=0.55)
    res_b2 = integrate_ns(ops, u_hat0, nu_val, kappa_val, "beta2", t_max=0.55)
    res_sm = integrate_ns(ops, u_hat0, nu_val, kappa_val, "smag4", t_max=0.55)

    apriori = run_apriori_test(ops, res_dns["u_hat"], nu_val)

    inertial = (res_dns["kbins"] >= 2) & (res_dns["kbins"] <= 10)
    spec_ref = res_dns["spec"][inertial]

    def spec_err(r):
        return float(np.mean(np.abs(r["spec"][inertial] - spec_ref) / (spec_ref + 1e-15))) * 100.0

    err_b0, err_b2, err_sm = spec_err(res_b0), spec_err(res_b2), spec_err(res_sm)

    print("\n" + "=" * 96)
    print("СВОДНАЯ ТАБЛИЦА РЕЗУЛЬТАТОВ ДЛЯ СТАТЬИ (АПРИОРНЫЙ VS АПОСТЕРИОРНЫЙ ТЕСТ, N = 48^3)")
    print("=" * 96)
    print(f"{'Модель УФ-замыкания':<38} | {'A priori r':<10} | {'max |ω|_∞':<9} | {'Искаж. E(k)':<11} | {'Kurtosis ω_x':<12}")
    print("-" * 96)
    print(f"{'Эталон DNS (κ = 0)':<38} | {'1.0000':<10} | {res_dns['wmax_peak']:<9.2f} | {'0.00%':<11} | {res_dns['kurtosis']:<12.2f}")
    print(f"{'Слабый логарифм (β = 0)':<38} | {apriori['r_b0']:<10.4f} | {res_b0['wmax_peak']:<9.2f} | {err_b0:<10.2f}% | {res_b0['kurtosis']:<12.2f}")
    print(f"{'Конформно-планковская (β = 2, δ = 1)':<38} | {apriori['r_b2']:<10.4f} | {res_b2['wmax_peak']:<9.2f} | {err_b2:<10.2f}% | {res_b2['kurtosis']:<12.2f}")
    print(f"{'Смагоринский / гипервязкость (β = 4)':<38} | {apriori['r_sm']:<10.4f} | {res_sm['wmax_peak']:<9.2f} | {err_sm:<10.2f}% | {res_sm['kurtosis']:<12.2f}")
    print("=" * 96)
    print(f"Время расчёта: {time.time() - t0:.1f} с")

    fig, axes = plt.subplots(1, 2, figsize=(12.2, 4.6))
    bins = np.linspace(0.0, 28.0, 56)

    for r, lbl, col, ls in [
        (res_dns, rf"Эталон DNS ($\kappa=0$, $\mathrm{{Kurt}}={res_dns['kurtosis']:.1f}$)", "black", "-"),
        (res_b2, rf"Наша модель ($\beta=2, \delta=1$, $\mathrm{{Kurt}}={res_b2['kurtosis']:.1f}$)", "crimson", "-"),
        (res_sm, rf"Смагоринский ($\beta=4$, $\mathrm{{Kurt}}={res_sm['kurtosis']:.1f}$)", "royalblue", "--"),
        (res_b0, rf"Слабый лог ($\beta=0$, $\mathrm{{Kurt}}={res_b0['kurtosis']:.1f}$)", "darkorange", ":"),
    ]:
        hist, edges = np.histogram(r["om_mag"].ravel(), bins=bins, density=True)
        centers = 0.5 * (edges[:-1] + edges[1:])
        axes[0].semilogy(centers, hist + 1e-6, color=col, ls=ls, lw=2.1, label=lbl)

    axes[0].set_title(r"1. Сохранение тяжёлых хвостов перемежаемости $P(|\omega|)$")
    axes[0].set_xlabel(r"Амплитуда завихрённости $|\omega|$")
    axes[0].set_ylabel("Плотность вероятности (PDF)")
    axes[0].grid(True, which="both", alpha=0.25)
    axes[0].legend(fontsize=8.0)

    names = ["Слабый лог\n(β = 0)", "Наша модель\n(β = 2, δ = 1)", "Смагоринский\n(β = 4)"]
    errs = [err_b0, err_b2, err_sm]
    colors = ["darkorange", "crimson", "royalblue"]
    bars = axes[1].bar(names, errs, color=colors, width=0.5, edgecolor="black")
    for b, e in zip(bars, errs):
        axes[1].text(b.get_x() + b.get_width() / 2, e + 0.5, f"{e:.1f}%", ha="center", fontweight="bold")
    axes[1].set_ylim(0, max(errs) * 1.22)
    axes[1].set_title(r"2. Искажение спектра энергии $E(k)$ в инерционном интервале")
    axes[1].set_ylabel(r"Средняя относительная ошибка $\Delta E_{\mathrm{rel}}$ [%]")
    axes[1].grid(True, axis="y", alpha=0.25)

    plt.tight_layout()
    plt.savefig("figures/real_jhtdb_intermittency_test.pdf", dpi=300)
    plt.savefig("figures/real_jhtdb_intermittency_test.png", dpi=200)
    print("✅ График сохранён: figures/real_jhtdb_intermittency_test.pdf")


if __name__ == "__main__":
    main()
