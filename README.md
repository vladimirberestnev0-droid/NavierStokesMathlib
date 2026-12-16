# NavierStokesMathlib

[![Lean 4 CI](https://github.com/vladimirberestnev0-droid/NavierStokesMathlib/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/vladimirberestnev0-droid/NavierStokesMathlib/actions/workflows/lean_action_ci.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25236700.svg)](https://doi.org/10.5281/zenodo.25236700) [![Hugging Face Dataset](https://img.shields.io/badge/Hugging%20Face-Dataset%20(444%20Theorems)-yellow?logo=huggingface)](https://huggingface.co/datasets/RrTon/NavierStokesMathlib-Lean4-PDE-Benchmark)

**Формальная верификация в Lean 4 / Mathlib локальной конформно-планковской регуляризации 3D-уравнений Навье — Стокса, 4D геометрии Вейля, голономного отскока LQC и наблюдательных ограничений LIGO.**

* **Масштаб и полнота:** **100  модулей Lean 4**, **444 теорем и лемм**, **66 конструктивных антивакуумных свидетелей (`witness_*`)**, **13 500 чистых строк кода**, **2 806 задач сборки `lake build`**.
* **Аксиоматическая чистота:** **0 заглушек `sorryAx`**, **0 пользовательских аксиом** — подтверждено централизованным аудитом `NavierStokesMathlib/AuditAll.lean` (все доказательства опираются исключительно на стандартные аксиомы ядра Lean 4: `propext`, `Classical.choice`, `Quot.sound`).

---

## Четырёхслойная архитектура формализации (`NavierStokesMathlib/`)

1. **Слой 1 — Фундаментальный функциональный анализ (`Layer1_Foundations/`, 9 модулей):**
   * Сходимость трёхмерного дзета-ряда Эпштейна $Z_3(2) = \sum_{k \in \mathbb{Z}^3 \setminus \{0\}} |k|^{-4}  11/5$) и поглощение кросс-градиента $\nabla(\varphi^2)$ в $H^2$ при **любом сколь угодно малом** $\kappa > 0$ (`SubcriticalW14Coercivity.lean`, `NonlinearH2CrossGradientClosure.lean`).
   * Конструктивный вывод бюджетов из галёркинских ОДУ (`GalerkinConformalClosure2.lean`), диагональная подпоследовательность Кантора по теореме Тихонова на $\mathbb{Z}^3 \times \mathbb{Q}$ (`CantorDiagonalGalerkin.lean`), непрерывное продолжение на $[0, T]$ (`ContinuousTimeGalerkinLimit.lean`) и стягивание меры планковского ядра $\mu(\Omega_{\mathrm{core}}) \le 2E_0 \kappa \to 0$ при $\kappa \to 0^+$ (`VanishingPlanckLimit.lean`).
   * Интегральный $L^1$-баланс гидродинамической спиральности и запрет аномальной диссипации Онзагера (`ConformalHelicityDissipation.lean`), принцип отбора подходящих слабых решений Каффарелли — Кона — Ниренберга при $\kappa \to 0^+$ (`CKNSelectionPrinciple.lean`) и конечномерный глобальный аттрактор под действием внешней силы (`GlobalAttractorDimension.lean`).

4. **Слой 4 — 4D геометрия Вейля, отскок LQC и физика высоких энергий (`Layer4_RicciEinsteinPlanck/`, 22 модуля) + верхний уровень (`GrandUnifiedEverything.lean`, `AuditAll.lean`):**
   * Вывод конформной вязкости $\nu_{\mathrm{eff}} = \nu\varphi^2(|\boldsymbol{\omega}|)$ из 1-петлевого лагранжиана Барвинского — Вилковыского, энтропии горизонта Вальда и предела Ковтуна — Сона — Старинца $\eta/s = \hbar/(4\pi k_B)$ (`WaldEntropyViscosity.lean`).
   * Строгая конформная инвариантность смешанного 4D тензора Вейля $C^\mu{}_{\nu\rho\sigma}(\varphi^2 g) = C^\mu{}_{\nu\rho\sigma}(g)$ и $\varphi^{-4}$-подавление приливной энергии Беля — Робинсона (`WeylConformalGeometry.lean`).
   * Голономный отскок LQC (`LQCHolonomyBounce.lean`), цилиндрический отскок растягивающейся вихревой трубки в метрике Кантовского — Сакса (`CylindricalVortexBounce.lean`), унитарность рассеяния Муханова — Сасаки (`GravitationalWaveEchoUnitarity.lean`) и беспараметрические предсказания для Einstein Telescope и LISA (`ParameterFreePredictions.lean`).

---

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
10. **`benchmark/`** — ML-датасет из 416 теорем Lean 4, 66 антивакуумных свидетелей и 386 рёбер зависимостей на [Hugging Face Datasets](https://huggingface.co).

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
  version      = {v2.0.0},
  doi          = {10.5281/zenodo.25236700},
  url          = {[https://doi.org](https://github.com/vladimirberestnev0-droid/NavierStokesMathlib)}
}
```
