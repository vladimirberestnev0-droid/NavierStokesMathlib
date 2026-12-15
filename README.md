# NavierStokesMathlib

**Формальная верификация в Lean 4 / Mathlib локальной конформно-планковской регуляризации трёхмерной несжимаемой гидродинамики, 4D геометрии Вейля, голономного отскока петлевой квантовой космологии (LQC) и наблюдательных ограничений LIGO**

---

## О проекте

**NavierStokesMathlib** — это иерархическая библиотека машинно-верифицированных доказательств в интерактивном доказателе теорем **Lean 4** (на базе Mathlib, без использования аксиомы `sorryAx` или пользовательских аксиом: **68 модулей, 304 теоремы и леммы, 11 382 чистых строк кода, 17 сквозных следствий в главной теореме**).

Проект формализует локальную конформно-планковскую регуляризацию трёхмерных уравнений Навье — Стокса на периодическом кубе $[0, L]^3$ как длинноволновый эффективный предел релятивистской гидродинамики $\nabla_\mu T^{\mu\nu} = 0$, термодинамики горизонтов Вальда, 4D конформной геометрии Вейля и петлевой квантовой гравитации (LQG/LQC), а также сопоставляет теоретические предсказания с открытыми данными гравитационно-волновых интерферометров LIGO (GWOSC):

* **Конструктивный функциональный анализ (Слои 1–2):** с нуля доказаны сходимость 3D-дзета-ряда Эпштейна $Z_3(2) = \sum_{k \neq 0} |k|^{-4} < \infty$, точное неравенство Пуанкаре на кубе $[0, L]^3$ ($c_P = 1/L^2$), идемпотентность конструктивного проектора Лере — Гельмгольца и равномерная сходимость полных несимметричных тригонометрических рядов Фурье (`FullPeriodicFourierSolver.lean`).
* **Замкнутая динамика УЧП, универсальность УФ-пополнения и глобальная регулярность (Слой 3):** доказаны коэрцитивность полного симметричного тензора вязких напряжений $\boldsymbol{\Pi} = 2\nu\varphi^2\mathbf{S}(\mathbf{u})$ (`SymmetricStrainDissipation.lean`), универсальность допустимых квантово-гравитационных УФ-пополнений с включением модели Ладыженской — Смагоринского (`UVUniversalityTheorem.lean`), замкнутый вывод баланса энстрофии и интегрального $H^2$-бюджета непосредственно из проекционного УЧП (`CubeEnergyBalanceFromPDE.lean`, `ClosedPDEConformalRegularity.lean`) и условная $C^\infty$-гладкость через критерий Била — Като — Майды (`MasterTheoremV3_GeometricZeta.lean`).
* **4D геометрия Вейля, вывод из первых принципов, LIGO и беспараметрические предсказания (Слой 4):**
  * Перенормировка вязкости $\nu_{\mathrm{eff}} = \nu \varphi^2(|\omega|)$ выведена из вариационной производной 1-петлевого лагранжиана Вальда $\partial\mathcal{L}_{\mathrm{Wald}}/\partial R$, предела Ковтуна — Сона — Старинца $\eta/s = \hbar/(4\pi k_B)$ и уравнения Райчаудхури (`WaldEntropyViscosity.lean`, `RelativisticFluidGravityLimit.lean`);
  * Доказаны строгая конформная инвариантность смешанного 4D тензора Вейля $C^\mu{}_{\nu\rho\sigma}(\varphi^2 g) = C^\mu{}_{\nu\rho\sigma}(g)$, конформное подавление приливной энергии Беля — Робинсона $\tilde{W}_{\mathrm{BR}} = W_{\mathrm{BR}}/\varphi^4 \le W_{\mathrm{BR}}$ и поглощение приливного растяжения Элерса — Эллиса конформной вязкостью (`WeylConformalGeometry.lean`);
  * Уравнение отскока выведено из голономной полимеризации связности Аштекара и минимального кванта площади $\Delta = 4\sqrt{3}\pi\gamma\ell_P^2$ (`LQCHolonomyBounce.lean`) и обобщено на растягивающуюся цилиндрическую вихревую трубку в метрике Кантовского — Сакса ($\dot{b} \ge 0 \implies \dot{a}(t_0) = 0$, `CylindricalVortexBounce.lean`);
  * Планковская интегральная граница ядра Био — Савара $4\pi(L - \ell_P)$ выведена из радиального обрезания ядра на радиусе отскока (`BiotSavartPlanckCutoff.lean`);
  * Доказаны УФ-обрезка лапласиана спиновых сетей $SU(2)$, обобщённый второй закон термодинамики из преобразования Боголюбова, унитарность рассеяния Муханова — Сасаки ($|R(k)|^2 + |T(k)|^2 = 1$), диссипативное подавление эха при $\alpha \ge 1$ (`GravitationalWaveEchoUnitarity.lean`) и жёсткие законы без подгоночных параметров (`ParameterFreePredictions.lean`).

Все 4 слоя объединены в единую сквозную теорему `grand_unified_all_layers_theorem` (**17 сквозных следствий**) с конструктивным антивакуумным свидетелем `witness_grand_unified_all_layers` и замкнутую теорему динамики УЧП `grand_unified_closed_pde_master_theorem` в файле `GrandUnifiedEverything.lean`.

---

## Четырёхслойная архитектура репозитория

```text
NavierStokesMathlib/
├── Layer1_Foundations/          # Неравенство Пуанкаре на [0,L]³, 3D дзета-ряд Эпштейна Z₃(2), div(rot u)=0
├── Layer2_SpectralGalerkin/     # Конструктивный проектор Лере, полный решатель Пуассона на 𝕋³, галёркинский предел
├── Layer3_ConformalRegularity/  # Замкнутый вывод баланса энстрофии из УЧП, тензор Π = 2νφ²S, универсальность УФ-пополнения
├── Layer4_RicciEinsteinPlanck/  # 4D геометрия Вейля, LQC-отскок, энтропия Вальда, спиновые сети SU(2), Боголюбов, предсказания
└── GrandUnifiedEverything.lean  # Главная сквозная теорема (17 следствий) и замкнутая теорема динамики УЧП
```

---

## Ключевые модули вывода из первых принципов

| Модуль | Главные теоремы | Математический и физический результат |
| :--- | :--- | :--- |
| `ClosedPDEConformalRegularity.lean`<br>`CubeEnergyBalanceFromPDE.lean` | `derive_cube_energy_balance_from_projected_pde`<br>`closed_pde_geometric_zeta_regularity` | Замкнутый вывод производной энстрофии $E_L'(s)$ и интегрального $H^2$-бюджета $(2/\nu)D_L(0)$ непосредственно из проекционного УЧП без входных гипотез. |
| `WeylConformalGeometry.lean` | `mixed_weyl_tensor_conformal_invariance`<br>`conformal_bel_robinson_suppression`<br>`weyl_tidal_stretching_absorbed_by_conformal_strain` | Конформная инвариантность 4D тензора Вейля $C^\mu{}_{\nu\rho\sigma}(\varphi^2 g) = C^\mu{}_{\nu\rho\sigma}(g)$, подавление приливной энергии Беля — Робинсона $\tilde{W}_{\mathrm{BR}} = W_{\mathrm{BR}}/\varphi^4$ и поглощение прилива Элерса — Эллиса. |
| `UVUniversalityTheorem.lean` | `uv_completion_universal_coercivity`<br>`ladyzhenskayaSmagorinsky_is_admissible_uv` | Доказана универсальность класса УФ-пополнений $\varphi_{\mathrm{UV}}^2 \ge \varphi_{\mathrm{log}}^2 \ge 1$ с включением гипервязкости Ладыженской — Смагоринского. |
| `WaldEntropyViscosity.lean` | `hasDerivAt_waldOneLoopLagrangian`<br>`derive_viscosity_renorm_from_wald_kss`<br>`derive_conformal_viscosity_from_wald_entropy` | Из производной лагранжиана Вальда $\partial\mathcal{L}_{\mathrm{Wald}}/\partial R = \varphi^2$ и предела КСС $\eta/s = \hbar/(4\pi k_B)$ выведена эффективная вязкость $\nu_{\mathrm{eff}} = \nu\varphi^2(|\omega|)$. |
| `SymmetricStrainDissipation.lean` | `strain_double_dot_grad_eq_norm_sq`<br>`conformal_symmetric_stress_coercivity` | Доказана коэрцитивность полного вязкого тензора напряжений $\boldsymbol{\Pi} = 2\nu\varphi^2\mathbf{S}(\mathbf{u})$: $\boldsymbol{\Pi} : \nabla\mathbf{u} = 2\nu\varphi^2\|\mathbf{S}\|_F^2 \ge 2\nu\|\mathbf{S}\|_F^2 \ge 0$. |
| `CylindricalVortexBounce.lean`<br>`LQCHolonomyBounce.lean` | `lqcCriticalDensity_eq_explicit`<br>`derive_lqc_friedmann_bounce_from_holonomy`<br>`cylindrical_vortex_radial_bounce` | Из кванта площади $\Delta = 4\sqrt{3}\pi\gamma\ell_P^2$ выведены критическая плотность отскока $\rho_{\mathrm{crit}}^{\mathrm{LQC}}$ и радиальный отскок растягивающейся вихревой трубки в метрике Кантовского — Сакса. |
| `GravitationalWaveEchoUnitarity.lean`<br>`ParameterFreePredictions.lean` | `wronskian_scattering_unitarity`<br>`viscous_echo_alpha_ge_one_suppression`<br>`mass_selective_echo_suppression` | Доказаны унитарность $|R(k)|^2 + |T(k)|^2 = 1$, диссипативное подавление эха при $\alpha \ge 1$ и масс-селективное затухание мягкого эха для Einstein Telescope. |

---

## Сборка и аудит аксиом

### Требования
* **Lean 4:** `v4.32.0-rc1` (управляется через `elan`)
* **Python 3.10+** (для численной и наблюдательной верификации): `numpy`, `scipy`, `matplotlib`, `h5py`, `requests`, `gwosc`

### Проверка формальных доказательств

```powershell
# 1. Полная сборка всех 68 модулей библиотеки
lake build

# 2. Сборка главной сквозной теоремы (17 следствий) и замкнутой теоремы УЧП
lake build NavierStokesMathlib.GrandUnifiedEverything

# 3. Запуск централизованного аудита аксиом
lake env lean NavierStokesMathlib/AuditAll.lean

# 4. Обновление сводного реестра теорем (ALL_THEOREMS.md)
py scripts/update_all_theorems.py
```

Все **304 теоремы и леммы** (включая конструктивные антивакуумные свидетели `witness_*`) зависят исключительно от трёх стандартных аксиом ядра Lean 4 (`propext`, `Classical.choice`, `Quot.sound`) и не содержат заглушек `sorryAx`.

---

## Численная и наблюдательная верификация (`simulations/`, `figures/`)

В репозитории представлен полный комплекс вычислительной верификации на Python с сохранением графиков в директорию `figures/`:

1. **Прямое 3D псевдоспектральное CFD-моделирование вихря Тейлора — Грина** (`1.py` / `2.py`, `figures/verified_navier_stokes_mathlib.png`):
   * Интегрирование 3D-уравнений Навье — Стокса на периодическом кубе $[0, 2\pi]^3$ схемой RK4 с точным проектором Лере — Гельмгольца ($\max |\nabla \cdot \mathbf{u}| = 4.987 \times 10^{-16}$) и правилом деалиасинга 2/3 Орзага ($\nu = 5 \cdot 10^{-4}$, $\kappa = 0.08$): подавление пика энстрофии $E(t)$ на **−46.0%**, пика палинстрофии $D(t)$ на **−70.9%**, интегрального $H^2$-бюджета на **−68.7%** и интеграла Била — Като — Майды на **−32.5%**.
2. **`simulations/lqc_bogoliubov_bounce.py`** (`figures/lqc_bogoliubov_bounce.png`) — интегрирование эффективной системы ОДУ LQC и модовых уравнений Боголюбова методом `DOP853` при $\gamma \approx 0.237533$ (невязка уравнения Фридмана $2.193 \times 10^{-15}$, точность вронскиана $3.012 \times 10^{-11}$, генерация энтропии Паркера $S_{\mathrm{vN}} = 0.352964\,k_B/\ell_P^3 > 0$).
3. **Наблюдательная проверка на открытых данных LIGO (GWOSC, GWTC-1/2/3)** (`simulations/ligo_echo_check3.py`, `simulations/soft_echo_search.py`, `simulations/ligo_gwtc_stacking.py`, `figures/ligo_gwtc_stacking.pdf`):
• Когерентный многодетекторный (H1+L1) анализ одиночных слияний O1–O3a (GW150914, GW170814, GW190521: $|R| < 0.0768\text{–}0.0919$, узкое окно 25–65 Гц $\alpha \ge 0.272$) и строгий фазово-инвариантный стэкинг 15 слияний вращающихся чёрных дыр Керра (формула Кардозу — Франца — Пани + off-source PSD): $R_{\mathrm{rms,on}} = 0.0694$ при фоне $\langle R_{\mathrm{bg}} \rangle = 0.0668 \pm 0.0103$ ($p = 0.353$), верхний предел $|R| < 0.0849$ ($95%\text{ CL}$) и нижний предел на 1-петлевую квантовую вязкость горизонта $\alpha \ge 0.567$ ($95%\text{ CL}$).
4. Космологический отпечаток и беспараметрические предсказания ($\gamma = 0.237533$, $\alpha = 1$) (simulations/cosmological_gw_imprint.py, simulations/parameter_free_predictions.py, figures/cosmological_gw_imprint.pdf, figures/parameter_free_predictions.pdf):
	• Einstein Telescope: масс-селективное мягкое эхо в полосе 15–60 Гц для слияний звёздных масс ($62,M_\odot$, $\langle R_{\mathrm{soft}} \rangle = 0.0678$, $\mathrm{SNR}_{\mathrm{echo}} = 10.17\sigma$) при полном подавлении для сверхтяжёлых остатков ($142,M_\odot$, $\mathrm{SNR} = 0.02\sigma$);
	• LISA / NANOGrav (PTA): универсальный резонансный излом спектра первичных гравитационных волн при $k_{\mathrm{break}} / k_{\mathrm{bounce}} = 0.0170$ с глубиной подавления $\mathcal{P}_T^{\mathrm{conf}} / \mathcal{P}_T^{\mathrm{LQC}} = 0.4669$ ($-53.3%$) и сдвигом наклона $\Delta n_T = +0.0054$ (точность вронскиана $1.94 \times 10^{-11}$).
powershell py 1.py py 2.py py simulations/lqc_bogoliubov_bounce.py py simulations/gw_echo_spectrum.py py simulations/ligo_echo_check3.py py simulations/viscous_echo_bounds.py py simulations/soft_echo_search.py py simulations/ligo_gwtc_stacking.py py simulations/cosmological_gw_imprint.py py simulations/parameter_free_predictions.py 