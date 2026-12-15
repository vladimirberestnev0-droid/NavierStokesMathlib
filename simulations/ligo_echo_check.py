import io
import h5py
import requests
import numpy as np
import matplotlib.pyplot as plt
from gwosc.datasets import event_gps
from gwosc.locate import get_event_urls
from scipy.signal import welch
from scipy.interpolate import interp1d
from scipy.optimize import curve_fit

# ============================================================================
# 1. ТЕОРЕТИЧЕСКАЯ ФОРМУЛА ИЗ LEAN 4 (`GravitationalWaveEchoUnitarity.lean`)
# ============================================================================

def gw_echo_power_modulation(f, R_amp, dt_echo, phi0):
    """
    Модуляция спектра мощности из `GravitationalWaveEchoUnitarity`:
    M(R_amp, delta_phi) = 1 + R_amp^2 + 2 * R_amp * cos(2 * pi * f * dt_echo + phi0)
    """
    delta_phi = 2.0 * np.pi * f * dt_echo + phi0
    return 1.0 + R_amp**2 + 2.0 * R_amp * np.cos(delta_phi)

def planck_echo_delay_estimate(M_solar):
    """
    Оценка задержки эха от планковского барьера:
    dt_echo ~ (4 * G * M / c^3) * ln(M / m_P)
    """
    G = 6.67430e-11
    c = 2.99792458e8
    M_sun = 1.98847e30
    m_planck = 2.176434e-8
    M = M_solar * M_sun
    t_g = G * M / c**3
    return 4.0 * t_g * np.log(M / m_planck)

# ============================================================================
# 2. ПРЯМАЯ ЗАГРУЗКА ОФИЦИАЛЬНЫХ HDF5-ДАННЫХ LIGO (GWOSC) БЕЗ GWPY
# ============================================================================

def fetch_ligo_hdf5_strain(event, detector="H1"):
    gps = event_gps(event)
    urls = get_event_urls(event, detector=detector, format="hdf5")
    # Выбираем стандартный 32-секундный файл (4 кГц)
    url = next((u for u in urls if "32sec" in u or "R1" in u), urls[0])
    print(f"🌐 Скачивание HDF5 с официального сервера GWOSC:\n   {url}")
    resp = requests.get(url, timeout=30)
    resp.raise_for_status()
    with h5py.File(io.BytesIO(resp.content), "r") as f:
        strain = f["strain"]["Strain"][:]
        t0 = f["meta"]["GPSstart"][()]
        dt = f["strain"]["Strain"].attrs["Xspacing"]
    fs = 1.0 / dt
    return strain, t0, fs, gps

def whiten_strain(strain, fs, fftlength=4.0):
    """Классическое частотное отбеливание (whitening) по оценке PSD Уэлча."""
    nperseg = int(fftlength * fs)
    freqs_psd, psd = welch(strain, fs=fs, nperseg=nperseg)
    psd_interp = interp1d(freqs_psd, psd, bounds_error=False, fill_value="extrapolate")
    
    n = len(strain)
    freqs_fft = np.fft.rfftfreq(n, d=1.0 / fs)
    hf = np.fft.rfft(strain)
    # Делим на корень из односторонней PSD (с нормировкой на частоту дискретизации)
    norm = np.sqrt(np.maximum(psd_interp(freqs_fft), 1e-50) * fs / 2.0)
    whitened = np.fft.irfft(hf / norm, n=n)
    return whitened

EVENT = "GW150914"
DETECTOR = "H1"
M_FINAL_SOLAR = 62.0

print(f"📡 Загрузка открытых данных LIGO для события {EVENT} ({DETECTOR})...")
strain, t0, fs, gps = fetch_ligo_hdf5_strain(EVENT, DETECTOR)
print(f"✅ Данные загружены: GPS_event = {gps}, длина = {len(strain)/fs:.0f} с, fs = {fs:.0f} Гц")

whitened = whiten_strain(strain, fs, fftlength=4.0)

def crop_segment(data, t_start_file, fs, seg_start, duration):
    i0 = int(round((seg_start - t_start_file) * fs))
    i1 = i0 + int(round(duration * fs))
    return data[i0:i1]

dt_theory = planck_echo_delay_estimate(M_FINAL_SOLAR)
t_duration = 1.2

def extract_normalized_spectrum(seg, ref_psd_mean=None):
    # Применяем окно Тьюки для подавления краевых эффектов БПФ
    window = np.hanning(len(seg))
    freqs = np.fft.rfftfreq(len(seg), d=1.0 / fs)
    psd = np.abs(np.fft.rfft(seg * window)) ** 2
    band = (freqs >= 40.0) & (freqs <= 300.0)
    f_b = freqs[band]
    norm = np.mean(psd[band]) if ref_psd_mean is None else ref_psd_mean
    return f_b, psd[band] / norm, np.mean(psd[band])

def fit_fabry_perot(f_b, M_spec):
    def model(f, R_amp, phi0):
        return gw_echo_power_modulation(f, R_amp, dt_theory, phi0)
    popt, pcov = curve_fit(
        model, f_b, M_spec,
        p0=[0.05, 0.0],
        bounds=([0.0, -np.pi], [1.0, np.pi]),
        maxfev=5000
    )
    return popt[0], popt[1], np.sqrt(np.diag(pcov))[0]

# ============================================================================
# 3. СТАТИСТИКА ПО НЕЗАВИСИМЫМ ШУМОВЫМ ОКНАМ ДО СЛИЯНИЯ (OFF-SOURCE)
# ============================================================================

# В 32-секундном файле обычно ~16 секунд до слияния; берём максимально возможное число окон
available_pre_time = (gps - t0) - 3.5
N_WINDOWS = max(8, int(available_pre_time // 1.25))
noise_R_samples = []
noise_psd_means = []

print(f"🎲 Оценка фонового распределения R_noise по {N_WINDOWS} независимым окнам...")
for idx in range(N_WINDOWS):
    win_start = gps - 3.0 - (idx + 1) * 1.25
    if win_start < t0 + 1.0:
        break
    seg = crop_segment(whitened, t0, fs, win_start, t_duration)
    f_band, M_n, psd_m = extract_normalized_spectrum(seg)
    R_n, _, _ = fit_fabry_perot(f_band, M_n)
    noise_R_samples.append(R_n)
    noise_psd_means.append(psd_m)

noise_R_samples = np.array(noise_R_samples)
mean_noise_psd = np.mean(noise_psd_means)

# ============================================================================
# 4. АНАЛИЗ ОКНА ПОСТРИНГДАУНА (ON-SOURCE) И РАСЧЁТ P-VALUE
# ============================================================================

echo_window = crop_segment(whitened, t0, fs, gps + 0.05, t_duration)
f_band, M_observed, _ = extract_normalized_spectrum(echo_window, ref_psd_mean=mean_noise_psd)
R_fit, phi_fit, R_err = fit_fabry_perot(f_band, M_observed)

p_value = np.mean(noise_R_samples >= R_fit)
R_noise_95 = np.percentile(noise_R_samples, 95)
R_upper_95 = max(R_fit, R_noise_95)

print("\n" + "=" * 65)
print(f"📊 СТАТИСТИЧЕСКИЙ ОТЧЁТ ПО СОБЫТИЮ {EVENT} ({DETECTOR}):")
print(f"   Теоретическая задержка планковского эха:  dt_echo = {dt_theory:.4f} с")
print(f"   Оценка в пострингдауне (On-source):       R_fit   = {R_fit:.4f} ± {R_err:.4f}")
print(f"   Средний фон по {len(noise_R_samples)} окнам (Off-source):   <R_bg>  = {np.mean(noise_R_samples):.4f} ± {np.std(noise_R_samples):.4f}")
print(f"   Эмпирический p-value (P(R_bg >= R_fit)):  p       = {p_value:.3f}")
print(f"   Наблюдаемая верхняя граница (95% CL):     R_upper = {R_upper_95:.4f}")
print(f"   Теоретическая огибающая (Lean 4):         M(f)   <= {(1 + R_upper_95)**2:.4f} <= 4.0")
print("=" * 65)

# ============================================================================
# 5. ВИЗУАЛИЗАЦИЯ СПЕКТРА И ГИСТОГРАММЫ ФОНОВОГО ШУМА
# ============================================================================

fig, axes = plt.subplots(1, 2, figsize=(13, 5))

axes[0].plot(f_band, M_observed, color="steelblue", alpha=0.55, lw=1, label="Данные пострингдауна $M(f)$")
axes[0].plot(f_band, gw_echo_power_modulation(f_band, R_fit, dt_theory, phi_fit), color="crimson", lw=1.5,
             label=f"Фит Фабри—Перо ($R_{{fit}}={R_fit:.3f}$)")
axes[0].axhline((1 + R_upper_95)**2, color="darkred", ls="--", lw=1.2,
                label=f"95% CL верхняя огибающая $(1+R_{{95}})^2 = {(1+R_upper_95)**2:.3f}$")
axes[0].set_title(f"Спектр пострингдауна {EVENT} ({DETECTOR})")
axes[0].set_xlabel("Частота $f$, Гц")
axes[0].set_ylabel("Нормированная мощность $M(f)$")
axes[0].set_ylim(0, min(6.0, np.percentile(M_observed, 99) * 1.3))
axes[0].legend(loc="upper right", fontsize=9)
axes[0].grid(True, alpha=0.3)

axes[1].hist(noise_R_samples, bins=8, color="slategray", alpha=0.75, edgecolor="black",
             label=f"Фон ({len(noise_R_samples)} окон до слияния)")
axes[1].axvline(R_fit, color="crimson", lw=2, label=f"Сигнал пострингдауна $R_{{fit}} = {R_fit:.3f}$ (p={p_value:.2f})")
axes[1].axvline(R_noise_95, color="darkorange", ls="--", lw=1.5, label=f"95% порог фона = {R_noise_95:.3f}")
axes[1].set_title("Распределение фоновых флуктуаций $R_{noise}$")
axes[1].set_xlabel("Коэффициент отражения $R_{amp}$")
axes[1].set_ylabel("Число окон")
axes[1].legend(loc="upper right", fontsize=9)
axes[1].grid(True, alpha=0.3)

plt.tight_layout()
plt.savefig("gw150914_echo_statistics.png", dpi=150)
print("🖼️ График сохранён в файл: gw150914_echo_statistics.png")
plt.show()
