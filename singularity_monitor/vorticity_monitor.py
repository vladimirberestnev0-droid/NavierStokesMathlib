"""
VorticitySingularityMonitor: Real-Time Vortex Collapse & Shear-Layer Precursor Detector
Derived from NavierStokesMathlib (VanishingPlanckLimit.lean & BrezisGallouetLogBound.lean).
"""

import numpy as np

class VorticitySingularityMonitor:
    """
    Потоковый диагностический монитор для экспериментальных данных (PIV, лидар, CFD):
    оценивает близость вихревого поля к критическому каскаду и долю объёма ядра коллапса.
    """

    def __init__(self, dx: float, kappa_alert: float = 1e-2, omega_0: float = 1.0):
        self.dx = float(dx)
        self.kappa_alert = float(kappa_alert)
        self.omega_0_sq = float(omega_0 ** 2)
        self.bkm_accumulated = 0.0
        self.prev_enstrophy = None

    def update(self, omega_vec: np.ndarray, dt: float) -> dict:
        """
        omega_vec: массив завихрённости формы (3, Nx, Ny, Nz)
        dt: шаг времени между кадрами измерений
        """
        omega_sq = np.sum(omega_vec ** 2, axis=0)
        omega_max = float(np.sqrt(np.max(omega_sq)))
        enstrophy = 0.5 * float(np.sum(omega_sq)) * (self.dx ** 3)
        volume = omega_sq.size * (self.dx ** 3)

        # Накопление интеграла Била — Като — Майды (индикатор суммарного напряжения)
        self.bkm_accumulated += omega_max * dt

        # Доля объёма активного ядра (теорема Чебышёва из VanishingPlanckLimit.lean)
        core_fraction = float(np.mean(omega_sq >= (1.0 / self.kappa_alert)))
        chebyshev_limit = (2.0 * enstrophy * self.kappa_alert) / volume

        # Скорость роста энстрофии dE/dt > 0 сигнализирует о растяжении вихревых трубок
        dE_dt = 0.0 if self.prev_enstrophy is None else (enstrophy - self.prev_enstrophy) / max(dt, 1e-12)
        self.prev_enstrophy = enstrophy

        # Индекс риска срыва/коллапса [0 .. 1]
        risk_index = min(1.0, (core_fraction / max(chebyshev_limit, 1e-12)) * 0.5 + (omega_max / 50.0) * 0.5)
        status = "CRITICAL_CASCADE" if (core_fraction > 0.005 or dE_dt > 100.0) else ("ELEVATED" if dE_dt > 0 else "LAMINAR_STABLE")

        return {
            "status": status,
            "omega_max": omega_max,
            "enstrophy": enstrophy,
            "dE_dt": dE_dt,
            "bkm_integral": self.bkm_accumulated,
            "core_fraction": core_fraction,
            "chebyshev_limit": chebyshev_limit,
            "risk_index": risk_index,
        }

if __name__ == "__main__":
    print("=" * 76)
    print("ТЕСТ ДЕТЕКТОРА ПРЕДВЕСТНИКОВ КОЛЛАПСА VorticitySingularityMonitor")
    print("=" * 76)
    rng = np.random.default_rng(7)
    monitor = VorticitySingularityMonitor(dx=2 * np.pi / 32, kappa_alert=5e-3)

    for step in range(1, 5):
        # Имитируем нарастающее сжатие вихревой трубки от шага к шагу
        amp = 2.0 * (2.2 ** step)
        omega = rng.normal(0, 1.0, (3, 32, 32, 32))
        omega[:, 14:18, 14:18, :] += amp
        report = monitor.update(omega, dt=0.05)
        print(
            f"Кадр {step} | Статус: {report['status']:16s} | max|w|={report['omega_max']:6.2f} "
            f"| dE/dt={report['dE_dt']:8.1f} | Ядро={report['core_fraction']*100:.2f}% (граница={report['chebyshev_limit']*100:.2f}%)"
        )
    print("=" * 76)
