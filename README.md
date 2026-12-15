# NavierStokesMathlib

[![DOI](https://zenodo.org10.5281/zenodo.25236700.svg)](https://doi.org)

**Формальная верификация в Lean 4 / Mathlib локальной конформно-планковской регуляризации 3D-уравнений Навье — Стокса, структурного изоморфизма с 4D геометрией Вейля и LQC, 3D DNS и байесовского анализа данных LIGO**

---

## О проекте

**NavierStokesMathlib** — это сквозная исследовательская платформа, объединяющая библиотеку машинно-верифицированных доказательств в интерактивном доказателе теорем **Lean 4** (на базе Mathlib, без аксиомы `sorryAx` и пользовательских аксиом: **77 рабочих модулей, 344 теоремы и леммы, 2806 задач сборки `lake build`, 17 сквозных следствий в главной теореме**), прямое трёхмерное псевдоспектральное численное моделирование (**3D DNS**) и байесовскую проверку предсказаний на открытых данных гравитационно-волновых интерферометров **LIGO** (GWOSC).

Проект решает три взаимосвязанные задачи:

1. **Конструктивный функциональный анализ и спектральные ОДУ (Слои 1–2):**
   * С нуля доказаны сходимость 3D дзета-ряда Эпштейна $Z_3(2) = \sum_{k \neq 0} |k|^{-4}  0$ и предел Галёркина — Кантора (Слой 3):**
   * Доказана коэрцитивность полного симметричного тензора вязких напряжений $\boldsymbol{\Pi} = 2\nu\varphi^2\mathbf{S}(\mathbf{u})$ (`SymmetricStrainDissipation.lean`) и универсальность допустимых квантово-гравитационных УФ-пополнений с включением модели Ладыженской — Смагоринского (`UVUniversalityTheorem.lean`).
   * **Снятие порогового ограничения $\alpha \ge 1$:** доказаны безусловная субкритичность в пространстве Соболева $W^{1,4}(\mathbb{T}^3)$ (режим Лионса $p = 4 > 11/5$) при любом сколь угодно малом $\kappa > 0$ (`SubcriticalW14Coercivity.lean`), поглощение кросс-градиента $\nabla(\varphi^2)$ в $H^2$-норме (`NonlinearH2CrossGradientClosure.lean`), конструктивный вывод бюджетов из конечномерных галёркинских ОДУ (`GalerkinConformalClosure2.lean`), единая диагональная подпоследовательность Кантора по теореме Тихонова на $\mathbb{Z}^3 \times \mathbb{Q}$ (`CantorDiagonalGalerkin.lean`), её непрерывное продолжение на $[0, T]$ (`ContinuousTimeGalerkinLimit.lean`), $C^\infty$-гладкость через критерий Била — Като — Майды (`MasterTheoremV3_GeometricZeta.lean`) и стягивание меры ядра коллапса $\mu(\Omega_{\mathrm{core}}) \le 2E_0 \kappa \to 0$ при $\kappa \to 0^+$ (`VanishingPlanckLimit.lean`).
3. **Машинно-верифицированный структурный изоморфизм с гравитацией и наблюдательные тесты (Слой 4):**
   * В Lean 4 установлен строгий структурный изоморфизм между регуляризацией Навье — Стокса, перенормировкой вязкости из 1-петлевого лагранжиана Вальда $\partial\mathcal{L}_{\mathrm{Wald}}/\partial R = \varphi^2$ и предела Ковтуна — Сона — Старинца $\eta/s = \hbar/(4\pi k_B)$ (`WaldEntropyViscosity.lean`), конформной инвариантностью 4D тензора Вейля $C^\mu{}_{\nu\rho\sigma}(\varphi^2 g) = C^\mu{}_{\nu\rho\sigma}(g)$ с подавлением приливной энергии Беля — Робинсона (`WeylConformalGeometry.lean`), голономным отскоком LQC ($\Delta = 4\sqrt{3}\pi\gamma\ell_P^2$, `LQCHolonomyBounce.lean`, `CylindricalVortexBounce.lean`), обрезанием ядра Био — Савара $4\pi(L - \ell_P)$ (`BiotSavartPlanckCutoff.lean`) и унитарностью рассеяния гравитационных волн ($|R(k)|^2 + |T(k)|^2 = 1$, `GravitationalWaveEchoUnitarity.lean`).

Все 4 слоя объединены в единую сквозную теорему `grand_unified_all_layers_theorem` (**17 сквозных следствий**) с антивакуумным свидетелем `witness_grand_unified_all_layers`, замкнутую теорему динамики УЧП `grand_unified_closed_pde_master_theorem` и субкритическую мастер-теорему предела Галёркина — Кантора `grand_unified_subcritical_galerkin_master_theorem` в файле `GrandUnifiedEverything.lean`.

---

## Четырёхслойная архитектура репозитория

```text
NavierStokesMathlib/
├── Layer1_Foundations/          # Неравенство Пуанкаре на [0,L]³, 3D дзета-ряд Эпштейна Z₃(2), div(rot u)=0
├── Layer2_SpectralGalerkin/     # Конструктивный проектор Лере, полный решатель на 𝕋³, модовые ОДУ Галёркина
├── Layer3_ConformalRegularity/  # Динамика УЧП, субкритичность W^{1,4} при κ > 0, предел Галёркина — Кантора, κ → 0⁺
├── Layer4_RicciEinsteinPlanck/  # 4D геометрия Вейля, LQC-отскок, энтропия Вальда, спиновые сети SU(2), Боголюбов
├── GrandUnifiedEverything.lean  # Главные сквозные теоремы проекта (17 следствий) и антивакуумный свидетель
└── AuditAll.lean                # Централизованный аудит аксиом по 85 ключевым теоремам всех 80 модулей
```

---

## Сборка и аудит аксиом Lean 4

### Требования
* **Lean 4:** `v4.32.0-rc1` (управляется через `elan`)
* **Python 3.10+:** `numpy`, `scipy`, `matplotlib`, `h5py`, `requests`, `gwosc`

```powershell
# 1. Полная сборка всех 80 модулей библиотеки (2806 задач)
lake build

# 2. Сборка главных сквозных теорем
lake build NavierStokesMathlib.GrandUnifiedEverything

# 3. Запуск централизованного аудита аксиом
lake env lean NavierStokesMathlib/AuditAll.lean

# 4. Обновление сводного реестра теорем (ALL_THEOREMS.md)
py scripts/update_all_theorems.py
```

Все **344 теоремы и леммы** зависят исключительно от трёх стандартных аксиом ядра Lean 4 (`propext`, `Classical.choice`, `Quot.sound`) и не содержат заглушек `sorryAx`.

---

## Вычислительный и наблюдательный контур (19 Python-скриптов)

### 1. Прямое 3D псевдоспектральное CFD-моделирование / 3D DNS (`figures/`)
* **`2.py`** и **`simulations/cfd_3d_conformal_tgv.py`** — 3D БПФ-моделирование вихря Тейлора — Грина на периодическом кубе $[0, 2\pi]^3$ ($48^3$ и $64^3$, $\nu = 5 \cdot 10^{-4}$, $\kappa = 0.08$, схема RK4, точный проектор Лере $\max|\nabla\cdot\mathbf{u}| \sim 10^{-16}$, деалиасинг $2/3$ Орзага): подавление пика энстрофии на **−46.0%**, палинстрофии на **−70.9%**, интегрального $H^2$-бюджета на **−68.7%** и интеграла Била — Като — Майды на **−32.5%** (`figures/verified_navier_stokes_mathlib.png`, `figures/cfd_3d_conformal_tgv.png`).
* **`simulations/planck_regularized_3d_dns.py`** — 3D DNS сталкивающихся антипараллельных вихревых трубок на решётке $64^3$ ($\nu = 3 \cdot 10^{-4}$) при $\kappa \in \{0,\, 0.0005,\, 0.002,\, 0.006\}$: подтверждает насыщение пика завихрённости $\|\boldsymbol{\omega}\|_{L^\infty}$ (до $-10.23\%$), сходимость к классическому каскаду при $\kappa \to 0^+$ (отличие $-0.28\%$ при $\kappa = 0.0005$) и линейное стягивание доли объёма планковского ядра $\mu(\Omega_{\mathrm{core}})/(2\pi)^3 \le 2E_{\max}\kappa/(2\pi)^3 \to 0$ (`figures/planck_regularized_3d_dns.pdf`).

### 2. Наблюдательный и байесовский анализ открытых данных LIGO / GWOSC
* **`simulations/ligo_echo_check.py`**, **`ligo_echo_check2.py`**, **`ligo_echo_check3.py`** — однодетекторный (`H1`) и когерентный двухдетекторный (`H1+L1`) анализ слияний O1–O3a (GW150914, GW170814, GW190521: $R_{\mathrm{upper}} < 0.0768\text{–}0.0919$, 95% CL) с off-source отбеливанием по спектру Уэлча.
* **`simulations/viscous_echo_bounds.py`** и **`simulations/soft_echo_search.py`** — пересчёт ограничений LIGO на 1-петлевую константу вязкости горизонта $\alpha$ и целевой поиск «мягкого эха» в низкочастотном окне `25–65 Гц` (`figures/viscous_echo_bounds.pdf`, `figures/soft_echo_search.pdf`).
* **`simulations/ligo_gwtc_stacking.py`** — фазово-инвариантный ансамблевый стэкинг 15–16 слияний чёрных дыр Керра из каталогов GWTC-1/2/3 с учётом спиновой задержки Кардозу — Франца — Пани: $R_{\mathrm{rms,on}} = 0.0694$ при фоне $\langle R_{\mathrm{bg}} \rangle = 0.0668 \pm 0.0103$ ($p = 0.353$), верхний предел $|R| < 0.0849$ и нижний предел $\alpha \ge 0.567$ (`figures/ligo_gwtc_stacking.pdf`).
* **`simulations/bayesian_echo_constraints.py`** — байесовский отбор моделей на основе **точного распределения Райса** (`scipy.stats.rice`) и построение 2D-карты исключения в плоскости $(\alpha, R_0)$: решающий байесовский фактор $\ln \mathcal{B}^{\mathrm{visc},\,\alpha=1}_{\mathrm{mirror}} = +42.07$ ($\mathcal{B} = 1.87 \times 10^{18}$) против бездиссипативного зеркального горизонта ($\alpha = 0$), полная совместимость с ОТО ($\ln \mathcal{B}^{\mathrm{visc},\,\alpha=1}_{\mathrm{GR}} = -0.51$) и байесовский нижний предел $\alpha \ge 1.314$ при $R_0 = 1$ (`figures/ligo_bayesian_2d_exclusion.pdf`).

### 3. Квантовая гравитация (LQC), беспараметрические прогнозы и валидаторы
* **`simulations/lqc_bogoliubov_bounce.py`** и **`simulations/gw_echo_spectrum.py`** — интегрирование ОДУ Гамильтона LQC ($\gamma \approx 0.237533$), модовых уравнений Боголюбова (невязка вронскиана $\sim 10^{-11}$, энтропия Паркера $S_{\mathrm{vN}} = 0.352964\,k_B/\ell_P^3 > 0$) и векторного уравнения Муханова — Сасаки (`figures/lqc_bogoliubov_bounce.png`, `figures/gw_planck_echo_spectrum.png`).
* **`simulations/cosmological_gw_imprint.py`** и **`simulations/parameter_free_predictions.py`** — расчёт предсказаний без свободных параметров ($\gamma = 0.237533$, $\alpha = 1$): масс-селективное мягкое эхо (`15–60 Гц`, $\mathrm{SNR} = 10.17\sigma$ при $62\,M_\odot$) для **Einstein Telescope**, универсальный резонансный излом спектра первичных гравитационных волн $k_{\mathrm{break}} / k_{\mathrm{bounce}} = 0.0170$ ($\mathcal{P}_T^{\mathrm{conf}}/\mathcal{P}_T^{\mathrm{LQC}} = 0.4669$) для **LISA / NANOGrav** и логарифмический хвост спектра 3D-турбулентности $E(k)$ (`figures/cosmological_gw_imprint.pdf`, `figures/parameter_free_predictions.pdf`).
• 1.py, simulate_phase_transition.py, validate_theory.py, validate_advanced.py, validate_all.py — прямой assert-аудит аналитических тождеств Lean 4 и регрессионный комплекс из 19 модульных проверок.
```powershell

Запуск основных скриптов верификации

py 1.py
py 2.py
py simulations/planck_regularized_3d_dns.py
py simulations/ligo_gwtc_stacking.py
py simulations/bayesian_echo_constraints.py
py simulations/lqc_bogoliubov_bounce.py
py simulations/cosmological_gw_imprint.py
py simulations/parameter_free_predictions.py
---

---

## ML-бенчмарк для LLM-доказателей (Hugging Face Datasets)

Все **344 теоремы и леммы**, **49 антивакуумных свидетелей (`witness_*`)** и **377 направленных рёбер зависимостей (DAG)** оформлены в виде структурированного датасета для обучения и тестирования AI-систем автоматического доказательства теорем в Lean 4 (`benchmark/`):

* **Hugging Face Hub:** [RrTon/NavierStokesMathlib-Lean4-PDE-Benchmark](https://huggingface.co)

---

---

## Прикладные инструменты (Applied Ecosystem)

На базе формально верифицированных теорем Lean 4 реализованы 5 готовых прикладных модулей:

1. **`cfd_stabilizer/` (`ConformalLESStabilizer`)** — инженерный стабилизатор подсеточной вязкости с адаптивным шагом CFL и защитой от численного взрыва (`NaN`) на грубых сетках без чрезмерной диссипации Смагоринского.
2. **`sciml_pinn/` (`ConformalNavierStokesPINNLoss`)** — дифференцируемая физически-информированная функция потерь (PyTorch / NumPy) для стабилизации обучения PINN и нейросетевых операторов (FNO) на 3D-турбулентности.
3. **`gw_echo_bayes/` (`RiceEchoBayesianAnalyzer`)** — универсальный байесовский пайплайн на точном распределении Райса для проверки моделей квантовых горизонтов по каталогам LIGO/Virgo/KAGRA.
4. **`cfl_codegen/` (`VerifiedCFLCodegen`)** — генератор автономного C99-ядра (`verified_conformal_step.c`) без динамической памяти с математически гарантированным безопасным шагом интегрирования $\Delta t$.
5. **`singularity_monitor/` (`VorticitySingularityMonitor`)** — потоковый диагностический детектор предвестников вихревого коллапса и срыва потока на основе неравенства Чебышёва и критерия Била — Като — Майды.

---

## Цитирование (Citation)

Если вы используете библиотеку Lean 4 `NavierStokesMathlib`, вычислительные скрипты или результаты статьи, пожалуйста, цитируйте архивный релиз Zenodo:

```bibtex
@software{berestnev_2026_navierstokesmathlib,
  author       = {Berestnev, Vladimir},
  title        = {{NavierStokesMathlib: Formal Verification in Lean 4 of Conformal-Planckian Regularization for 3D Navier-Stokes Equations, 4D Weyl Geometry, LQC Bounce, and Bayesian LIGO Constraints}},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {v1.0.1},
  doi          = {10.5281/zenodo.25236700},
  url          = {https://doi.org}
}
```


## Прикладная экосистема (6 инженерных пакетов)

Подробное описание прикладных модулей на Python, PyTorch/JAX и C99 (cfd_stabilizer/, sciml_pinn/, gw_echo_bayes/, cfl_codegen/, singularity_monitor/, enchmark/) см. в [APPLIED_TOOLS.md](APPLIED_TOOLS.md).
