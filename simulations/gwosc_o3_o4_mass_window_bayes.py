import os, glob
import h5py
import numpy as np
import matplotlib.pyplot as plt
from scipy import signal, special

G_N, c_light, M_sun, hbar = 6.6743e-11, 2.99792458e8, 1.9885e30, 1.0545718e-34
m_P = np.sqrt(hbar * c_light / G_N)

EVENTS_CACHED = [
    ("GW150914-v3", 1126259462.4, 62.0, 0.68),
    ("GW170104-v2", 1167559936.6, 48.7, 0.64),
    ("GW190412-v3", 1239082262.2, 37.3, 0.67),
    ("GW190828_063405-v2", 1251009263.8, 54.9, 0.75),
    ("GW200129_065458-v1", 1264316116.4, 60.2, 0.73),
]

def rice_log_likelihood(r_obs, r_sig, sigma_n):
    x = (r_obs * r_sig) / (sigma_n**2)
    return np.log(np.maximum(r_obs, 1e-30) / (sigma_n**2)) - (r_obs**2 + r_sig**2) / (2.0 * sigma_n**2) + x + np.log(special.i0e(x))

def rerun_clean_baseline():
    tau_grid = np.linspace(0.85, 3.35, 500)
    tau_off = np.linspace(4.5, 8.0, 700)
    alpha_grid = np.linspace(0.0, 1.5, 61)
    log_bayes_total = np.zeros_like(alpha_grid)
    stacked_z = np.zeros_like(tau_grid)
    stacked_off = np.zeros_like(tau_off)
    valid_streams = 0

    for ev_name, gps_m, M_solar, chi_f in EVENTS_CACHED:
        M_f = M_solar * M_sun
        mass_ratio = M_f / m_P
        t_g = G_N * M_f / c_light**3
        dt_kerr = 2.0 * t_g * (1.0 + 1.0 / np.sqrt(1.0 - chi_f**2)) * np.log(mass_ratio)
        gamma_base = (16.0 * np.pi / 3.0) * np.log(mass_ratio)

        for det in ["H1", "L1"]:
            short = ev_name.split("-")[0]
            matches = [p for p in glob.glob("**/*.hdf5", recursive=True) if det in os.path.basename(p) and (short in os.path.basename(p) or str(int(gps_m))[:6] in os.path.basename(p))]
            if not matches:
                continue
            with h5py.File(matches[0], "r") as f:
                dt = float(f["strain"]["Strain"].attrs["Xspacing"])
                t0 = float(f["meta"]["GPSstart"][()])
                data = f["strain"]["Strain"][:].astype(np.float64)
                t_arr = t0 + np.arange(len(data)) * dt
                if len(data) > 4096 * 64:
                    m = (t_arr >= gps_m - 20.0) & (t_arr <= gps_m + 12.0)
                    t_arr, data = t_arr[m], data[m]

            fs = round(1.0 / (t_arr[1] - t_arr[0]))
            freqs, psd = signal.welch(data, fs=fs, nperseg=int(4 * fs))
            nt = len(data)
            hf = np.fft.rfft(data)
            ff = np.fft.rfftfreq(nt, d=1.0 / fs)
            white_hf = hf / np.sqrt(np.maximum(np.interp(ff, freqs, psd), 1e-50) * fs / 2.0)

            Omega = 2.0 * np.pi * ff * t_g
            f_band = np.linspace(15.0, 60.0, 50)
            H_kernel = np.zeros_like(hf, dtype=complex)
            for n in range(1, 4):
                H_kernel += (np.exp(-gamma_base * (Omega**2)) ** n) * ((-1.0) ** n)
            H_kernel[(ff < 15.0) | (ff > 60.0)] = 0.0

            env = np.abs(signal.hilbert(np.fft.irfft(white_hf * H_kernel, n=nt)))
            bg = (t_arr >= gps_m - 14.0) & (t_arr <= gps_m - 2.0)
            mu_bg, sd_bg = np.mean(env[bg]), np.std(env[bg])
            sigma_rayleigh = np.sqrt(np.mean(env[bg]**2) / 2.0)

            z_on = (np.interp(gps_m + tau_grid * dt_kerr, t_arr, env) - mu_bg) / sd_bg
            z_off = (np.interp(gps_m + tau_off * dt_kerr, t_arr, env) - mu_bg) / sd_bg
            stacked_z += z_on
            stacked_off += z_off
            valid_streams += 1

            r_obs_echoes = np.interp(gps_m + np.array([1.0, 2.0, 3.0]) * dt_kerr, t_arr, env)
            ll_gr = np.sum(rice_log_likelihood(r_obs_echoes, 0.0, sigma_rayleigh))
            a_rd = 4.0 * sigma_rayleigh
            for idx_a, a_val in enumerate(alpha_grid):
                r_band_a = np.exp(-a_val * gamma_base * (2.0 * np.pi * f_band * t_g)**2)
                r_band_1 = np.exp(-1.0 * gamma_base * (2.0 * np.pi * f_band * t_g)**2)
                overlap = np.sum(r_band_a * r_band_1) / np.sqrt(np.sum(r_band_a**2) * np.sum(r_band_1**2))
                r_eff_n = np.array([a_rd * overlap * (np.mean(r_band_a) ** n) for n in range(1, 4)])
                log_bayes_total[idx_a] += (np.sum(rice_log_likelihood(r_obs_echoes, r_eff_n, sigma_rayleigh)) - ll_gr)

    stacked_z /= np.sqrt(valid_streams)
    stacked_off /= np.sqrt(valid_streams)
    off_mu, off_sd = np.mean(stacked_off), np.std(stacked_off)
    stacked_z = (stacked_z - off_mu) / off_sd

    post = np.exp(log_bayes_total - np.max(log_bayes_total))
    cdf = np.cumsum(post) / np.sum(post)
    alpha_lower_95 = float(alpha_grid[np.searchsorted(cdf, 0.05)])
    lnB_visc_vs_mirror = float(log_bayes_total[np.argmin(np.abs(alpha_grid - 1.0))] - log_bayes_total[0])
    lnB_visc_vs_gr = float(log_bayes_total[np.argmin(np.abs(alpha_grid - 1.0))])
    peak_echo_window = float(np.max(stacked_z[(tau_grid >= 0.90) & (tau_grid <= 3.15)]))

    print("=" * 84)
    print(f"CLEAN FAR-OFF-SOURCE NORMALIZED SUMMARY ({valid_streams} LIGO O1-O3b STREAMS):")
    print(f"  - 95% CL lower bound on viscous coupling:           alpha >= {alpha_lower_95:.3f}")
    print(f"  - Log Bayes Factor (Viscous alpha=1 vs Mirror=0):   ln B = {lnB_visc_vs_mirror:+.2f}")
    print(f"  - Log Bayes Factor (Viscous alpha=1 vs Pure GR):    ln B = {lnB_visc_vs_gr:+.2f}")
    print(f"  - Peak stack in echo window tau in [0.90, 3.15]:    {peak_echo_window:.2f} sigma")
    print("=" * 84)

    fig, axes = plt.subplots(1, 2, figsize=(12.2, 4.6))
    axes[0].plot(alpha_grid, log_bayes_total, color="crimson", lw=2.3, label=r"$\ln \mathcal{B}(\alpha)$ vs. Pure GR")
    axes[0].axvline(alpha_lower_95, color="royalblue", ls="--", lw=1.6, label=rf"95% CL lower bound ($\alpha \geq {alpha_lower_95:.3f}$)")
    axes[0].axvline(1.0, color="black", ls=":", lw=1.4, label=r"LQG horizon saturation ($\alpha_{\mathrm{eff}} = 1$)")
    axes[0].set_ylim(max(-45.0, np.min(log_bayes_total)), 5.0)
    axes[0].set_title(f"1. Bayesian Rice Model Selection ({valid_streams} Streams, O1-O3b)")
    axes[0].set_xlabel(r"Dimensionless Horizon Viscous Coupling $\alpha$")
    axes[0].set_ylabel(r"Log Bayes Factor $\ln \mathcal{B}_{\mathrm{GR}}(\alpha)$")
    axes[0].grid(True, alpha=0.25)
    axes[0].legend(fontsize=8.2)

    axes[1].plot(tau_grid, stacked_z, color="crimson", lw=2.0, label=rf"Soft-band stack (15-60 Hz), peak {peak_echo_window:.2f}$\sigma$")
    for n_echo in range(1, 4):
        axes[1].axvline(n_echo, color="black", ls="--", lw=1.1, alpha=0.7)
        axes[1].text(n_echo + 0.03, max(2.2, peak_echo_window * 0.85), f"Echo #{n_echo}", fontsize=8.5)
    axes[1].axhline(0, color="gray", ls=":", lw=1.0)
    axes[1].set_title(r"2. Coherent Stack in Mass Window $M_f \in [35, 65]\,M_\odot$")
    axes[1].set_xlabel(r"Dimensionless post-merger time $\tau = (t - t_{\mathrm{merger}})/\Delta t_{\mathrm{Kerr}}$")
    axes[1].set_ylabel(r"Far-off-source normalized $Z_{\mathrm{stack}}(\tau)$ [$\sigma$]")
    axes[1].grid(True, alpha=0.25)
    axes[1].legend(fontsize=8.2)

    plt.tight_layout()
    plt.savefig("figures/gwosc_o3_o4_mass_window_bayes.pdf", dpi=300)
    plt.savefig("figures/gwosc_o3_o4_mass_window_bayes.png", dpi=200)
    print("OK: updated figures/gwosc_o3_o4_mass_window_bayes.pdf")

if __name__ == "__main__":
    rerun_clean_baseline()