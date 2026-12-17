

# NavierStokesMathlib

[![Lean 4 CI](https://github.com/vladimirberestnev0-droid/NavierStokesMathlib/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/vladimirberestnev0-droid/NavierStokesMathlib/actions/workflows/lean_action_ci.yml)
[![Software DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25301741.svg)](https://doi.org/10.5281/zenodo.25301741)
[![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25302991.svg)](https://zenodo.org/records/25302991)
[![Hugging Face Dataset](https://img.shields.io/badge/🤗%20Hugging%20Face-NavierStokesMathlib%20Benchmark-yellow)](https://huggingface.co/datasets/RrTon/NavierStokesMathlib-Lean4-PDE-Benchmark)
[![LaTeX Source](https://img.shields.io/badge/LaTeX-Source-blue)](https://github.com/vladimirberestnev0-droid/NavierStokesMathlib/blob/main/main.tex)



**Формальная верификация в Lean 4 / Mathlib локальной конформно-планковской регуляризации 3D-уравнений Навье — Стокса, 4D геометрии Вейля, голономного отскока LQC и наблюдательных ограничений LIGO.**

* **Масштаб и полнота:** **100 модулей Lean 4**, **445 теорем и лемм**, **75 антивакуумных свидетеля (`witness_*`)**, **16 869 чистых строк кода**, **2 832 задач сборки `lake build`**.
* **Аксиоматическая чистота:** **0 заглушек `sorryAx`**, **0 пользовательских аксиом** — подтверждено централизованным аудитом `NavierStokesMathlib/AuditAll.lean` (все доказательства опираются исключительно на стандартные аксиомы ядра Lean 4: `propext`, `Classical.choice`, `Quot.sound`).

---

## Четырёхслойная архитектура формализации (`NavierStokesMathlib/`)

1. **Слой 1 — Фундаментальный функциональный анализ (`Layer1_Foundations/`, 11 модулей):**
   * Сходимость 3D дзета-ряда Эпштейна $Z_3(2) < \infty$ (`EpsteinZeta3D.lean`), 1D-лемма Агмона из FTC (`Agmon1DFromFTC.lean`), 3D-неравенство Пуанкаре на кубе $[0,L]^3$ без граничного условия Дирихле (`Cube3PoincareClosed.lean`), соленоидальность $\nabla\cdot(\nabla\times\mathbf{u})=0$ (`div_curl_eq_zero.lean`) и вложение Соболева $H^1 \hookrightarrow L^6$ (`SobolevL6FromAgmon3D.lean`).
2. **Слой 2 — Спектральный проектор Лере и решатель Пуассона (`Layer2_SpectralGalerkin/`, 23 модуля):**
   * Полный периодический решатель Пуассона на $\mathbb{T}^3$ (`FullPeriodicFourierSolver.lean`), самосопряжённый проектор Лере $\mathbb{P}$ (`LerayOrthogonalityL2.lean`), антисимметрия резонансных триад (`TriadicSkewSymmetry.lean`) и существование галёркинских траекторий по Пикару (`ExplicitGalerkinPicard.lean`).
3. **Слой 3 — Конформно-планковская регулярность УЧП (`Layer3_ConformalRegularity/`, 33 модуля):**
   * Барьер масштабирования $\kappa^{-3} \to +\infty$ (`ClayScalingBarrier.lean`), безусловная субкритичность в $W^{1,4}$ ($p = 4 > 11/5$) при **любом** $\kappa > 0$ (`SubcriticalW14Coercivity.lean`), замыкание кросс-градиента $\nabla(\varphi^2)$ (`NonlinearH2CrossGradientClosure.lean`), предел Галёркина — Кантора (`CantorDiagonalGalerkin.lean`), запрет взрыва Бакмастера — Алпёге (`BuckmasterAlpegeBlowupSuppression.lean`), оптимальность $(\beta=2,\delta=1)$ (`OptimalLogarithmicExponent.lean`) и единственность отбора за $T^*$ (`PostBlowupUniquenessSelection.lean`).
4. **Слой 4 — 4D/5D геометрия Вейля, отскок LQC и астрофизика (`Layer4_RicciEinsteinPlanck/`, 32 модуля) + верхний уровень (`GrandUnifiedEverything.lean`, `AuditAll.lean`):**
   * Вывод $\nu_{\mathrm{eff}} = \nu\varphi^2$ из 1-петлевого действия Барвинского — Вилковыского, энтропии Вальда и предела КСС (`HeatKernelFirstPrinciples.lean`, `WaldEntropyViscosity.lean`), конформная инвариантность 4D тензора Вейля и 5D-подъём (`WeylConformalGeometry.lean`, `Weyl5DWarpedLift.lean`), голономный отскок LQC (`LQCHolonomyBounce.lean`), насыщение $\alpha_{\mathrm{eff}} \to 1$ (`LqcHorizonMicrostateAlpha.lean`) и мультиэхо для Einstein Telescope (`EinsteinTelescopeMultiEcho.lean`).

## Быстрый старт и воспроизводимость

### 1. Сборка Lean 4 и аудит аксиом
```bash
lake build
lake env lean NavierStokesMathlib/AuditAll.lean
py scripts/update_all_theorems.py
```

### 2. Численная и наблюдательная верификация (`simulations/`, 19 скриптов)
```bash
py simulations/planck_regularized_3d_dns.py
py simulations/ligo_gwtc_stacking.py
py simulations/bayesian_echo_constraints.py
py simulations/parameter_free_predictions.py
```

---

### 3. Быстрый старт прикладных инструментов (MWE без установки Lean 4)

Запуск готовых CLI-демо для стабилизации PINN, аудита ML-турбулентности и генерации сертифицированного C99-ядра (полный список из 10 MWE с ожидаемым выводом см. в [APPLIED_TOOLS.md](APPLIED_TOOLS.md)):

```bash
pip install -r requirements.txt
python sciml_pinn/conformal_pinn_loss.py
python uv_closure_benchmark/uv_auditor.py
python cfl_codegen/verified_cfl_codegen.py
```

## Прикладная экосистема (`APPLIED_TOOLS.md`, 10 модулей)

На базе верифицированных теорем Lean 4 реализованы 10 прикладных программных модулей (подробное описание и результаты тестов см. в [`APPLIED_TOOLS.md`](APPLIED_TOOLS.md)):

1. **`cfd_stabilizer/` (`ConformalLESStabilizer`)** — инженерный стабилизатор подсеточной вязкости с адаптивным шагом CFL и защитой от численного взрыва (`NaN`) на грубых сетках.
2. **`sciml_pinn/` (`ConformalNavierStokesPINNLoss`)** — дифференцируемая физически-информированная функция потерь (PyTorch / NumPy) для стабилизации обучения PINN и нейросетевых операторов (FNO).
3. **`gw_echo_bayes/` (`RiceEchoBayesianAnalyzer`)** — универсальный байесовский пайплайн на точном распределении Райса для проверки моделей квантовых горизонтов по каталогам LIGO/Virgo/KAGRA.
4. **`cfl_codegen/` (`VerifiedCFLCodegen`)** — генератор автономного C99-ядра (`verified_conformal_step.c`) без динамической памяти с сертифицированным шагом интегрирования $\Delta t$.
5. **`singularity_monitor/` (`VorticitySingularityMonitor`)** — потоковый диагностический детектор предвестников вихревого коллапса на основе неравенства Чебышёва и критерия Била — Като — Майды.
6. **`spin_network_gnn/` (`SpinNetworkGraphLaplacian`)** — спектрально-ограниченный графовый лапласиан на спиновых сетях $SU(2)$ для защиты GNN и неструктурированных сеток от *oversmoothing*.
7. **`lqc_cosmo_forecast/` (`LQCBounceForecastTool`)** — беспараметрический симулятор квантового отскока LQC, энтропии Паркера и спектра первичных гравитационных волн для миссий LISA и NANOGrav.
8. **`uv_closure_benchmark/` (`UVClosureAuditor`)** — автоматический формальный «техосмотр» нейросетевых моделей турбулентности (ML-LES) на соответствие классу `AdmissibleUVCompletion`.
9. **`wasserstein_flow_reg/` (`WassersteinFlowRegularizer`)** — неинвазивный $W^{1,4}$-регуляризатор якобиана для генеративных моделей Flow Matching и Continuous Normalizing Flows.
10. **`benchmark/`** — ML-датасет из 445 теорем Lean 4, 75 антивакуумных свидетеля и 500 рёбер зависимостей на [Hugging Face Datasets](https://huggingface.co/datasets/RrTon/NavierStokesMathlib-Lean4-PDE-Benchmark).

---

## Материалы и публикации

* **LaTeX-манускрипт статьи:** [`main.tex`](main.tex) (англоязычная версия для arXiv) и [`Статья.txt`](Статья.txt) (русскоязычная версия).
* **Сводный реестр теорем:** [`ALL_THEOREMS.md`](ALL_THEOREMS.md).
* **Публикационные графики:** папка [`figures/`](figures/).

---

## Цитирование (Citation)

Если вы используете библиотеку Lean 4 `NavierStokesMathlib`, прикладные модули или результаты статьи, пожалуйста, цитируйте архивный релиз Zenodo:

```bibtex
@software{berestnev_2026_navierstokesmathlib,
  author       = {Berestnev, Vladimir},
  title        = {{NavierStokesMathlib: Formal Verification in Lean 4 of Conformal-Planckian Regularization for 3D Navier-Stokes Equations, 4D Weyl Geometry, LQC Bounce, and Bayesian LIGO Constraints}},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {v2.1.0},
  doi          = {10.5281/zenodo.25236699},
  url          = {https://doi.org/10.5281/zenodo.25236699}
}
```
