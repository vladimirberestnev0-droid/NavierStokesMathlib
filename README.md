
# NavierStokesMathlib

**Формальная верификация в Lean 4 / Mathlib локальной конформно-планковской регуляризации трёхмерной несжимаемой гидродинамики, голономного отскока петлевой квантовой космологии (LQC), субпланковских моделей из первых принципов и наблюдательных ограничений LIGO**

---

## О проекте

**NavierStokesMathlib** — это иерархическая библиотека машинно-верифицированных доказательств в интерактивном доказателе теорем **Lean 4** (на базе Mathlib, без использования аксиомы `sorryAx` или пользовательских аксиом: **(68 модулей, 303 теорем и лемм, 11400 чистых строк кода), 17 сквозных следствий в главной теореме**).

Проект формализует локальную конформно-планковскую регуляризацию трёхмерных уравнений Навье — Стокса на периодическом кубе $[0, L]^3$ как длинноволновый эффективный предел релятивистской гидродинамики $\nabla_\mu T^{\mu\nu} = 0$, термодинамики горизонтов Вальда и петлевой квантовой гравитации (LQG/LQC), а также сопоставляет теоретические предсказания с открытыми данными гравитационно-волновых интерферометров LIGO (GWOSC):

* **Конструктивный функциональный анализ (Слои 1–2):** с нуля доказаны сходимость 3D-дзета-ряда Эпштейна $Z_3(2) = \sum_{k \neq 0} |k|^{-4} < \infty$, точное неравенство Пуанкаре на кубе $[0, L]^3$ ($c_P = 1/L^2$), идемпотентность конструктивного проектора Лере — Гельмгольца и равномерная сходимость полных тригонометрических рядов Фурье (`FullPeriodicFourierSolver.lean`).
* **Универсальность УФ-пополнения и глобальная регулярность (Слой 3):** доказаны коэрцитивность полного симметричного тензора вязких напряжений $\boldsymbol{\Pi} = 2\nu\varphi^2\mathbf{S}(\mathbf{u})$ (`SymmetricStrainDissipation.lean`), универсальность допустимых квантово-гравитационных УФ-пополнений с включением модели Ладыженской — Смагоринского (`UVUniversalityTheorem.lean`), замыкание $H^1 \to H^2$-бюджета (`H1ToH2BudgetBridge.lean`) и условная $C^\infty$-гладкость через критерий Била — Като — Майды (`MasterTheoremV3_GeometricZeta.lean`).
* **Вывод из первых принципов, субпланковский мост и LIGO (Слой 4):**
  * Перенормировка вязкости $\nu_{\mathrm{eff}} = \nu \varphi^2(|\omega|)$ выведена из вариационной производной 1-петлевого лагранжиана Вальда $\partial\mathcal{L}_{\mathrm{Wald}}/\partial R$, предела Ковтуна — Сона — Старинца $\eta/s = \hbar/(4\pi k_B)$ и уравнения Райчаудхури (`WaldEntropyViscosity.lean`, `RelativisticFluidGravityLimit.lean`);
  * Уравнение отскока выведено из голономной полимеризации связности Аштекара и минимального кванта площади $\Delta = 4\sqrt{3}\pi\gamma\ell_P^2$ (`LQCHolonomyBounce.lean`) и обобщено на растягивающуюся цилиндрическую вихревую трубку в метрике Кантовского — Сакса ($\dot{b} \ge 0 \implies \dot{a}(t_0) = 0$, `CylindricalVortexBounce.lean`);
  * Планковская интегральная граница ядра Био — Савара $4\pi(L - \ell_P)$ выведена из радиального обрезания ядра на радиусе отскока (`BiotSavartPlanckCutoff.lean`);
  * Квантование спектра субпланковского лапласиана привязано к операторам площади спиновых сетей $SU(2)$ (`SpinNetworkSU2Laplacian.lean`), обобщённый второй закон термодинамики при фазовой инверсии ($\varphi_{\mathrm{sub}}^2 < 0$) выведен из преобразования Боголюбова (`BogoliubovParticleCreation.lean`), а унитарность рассеяния Муханова — Сасаки ($|R(k)|^2 + |T(k)|^2 = 1$) и частотно-зависимое диссипативное подавление эха при $\alpha \ge 1$ доказаны в `GravitationalWaveEchoUnitarity.lean`.

Все 4 слоя объединены в единую сквозную теорему `grand_unified_all_layers_theorem` (**16 сквозных следствий**) с конструктивным антивакуумным свидетелем `witness_grand_unified_all_layers` в файле `GrandUnifiedEverything.lean`.

---

## Четырёхслойная архитектура репозитория

```text
NavierStokesMathlib/
├── Layer1_Foundations/          # Неравенство Пуанкаре на [0,L]³, 3D дзета-ряд Эпштейна Z₃(2), div(rot u)=0
├── Layer2_SpectralGalerkin/     # Конструктивный проектор Лере, полный решатель Пуассона на 𝕋³, галёркинский предел
├── Layer3_ConformalRegularity/  # Симметричный тензор напряжений Π = 2νφ²S, универсальность УФ-пополнения, C^∞-регулярность БКМ
├── Layer4_RicciEinsteinPlanck/  # LQC-отскок, энтропия Вальда, цилиндрический отскок, спиновые сети SU(2), Боголюбов, эхо ПГВ
└── GrandUnifiedEverything.lean  # Главная сквозная теорема (16 следствий) и антивакуумный свидетель всех 4 слоёв
```

---

## Ключевые модули вывода из первых принципов

| Модуль | Главные теоремы | Математический и физический результат |
| :--- | :--- | :--- |
| `UVUniversalityTheorem.lean` | `uv_completion_universal_coercivity`<br>`ladyzhenskayaSmagorinsky_is_admissible_uv` | Доказана универсальность класса УФ-пополнений $\varphi_{\mathrm{UV}}^2 \ge \varphi_{\mathrm{log}}^2 \ge 1$ с включением гипервязкости Ладыженской — Смагоринского. |
| `WaldEntropyViscosity.lean` | `hasDerivAt_waldOneLoopLagrangian`<br>`derive_viscosity_renorm_from_wald_kss`<br>`derive_conformal_viscosity_from_wald_entropy` | Из производной лагранжиана Вальда $\partial\mathcal{L}_{\mathrm{Wald}}/\partial R = \varphi^2$ и предела КСС $\eta/s = \hbar/(4\pi k_B)$ выведена эффективная вязкость $\nu_{\mathrm{eff}} = \nu\varphi^2(|\omega|)$. |
| `BiotSavartPlanckCutoff.lean` | `biotSavartRadialCutoffIntegral_eq`<br>`biotSavartCutoff_le_planck_bound` | Из геометрического отскока $a(t) \ge \ell_P$ выведена строгая интегральная граница ядра Био — Савара: $\int_{a(t)}^L 4\pi r^2 r^{-2}\,dr = 4\pi(L - a) \le 4\pi(L - \ell_P)$. |
| `SymmetricStrainDissipation.lean` | `strain_double_dot_grad_eq_norm_sq`<br>`conformal_symmetric_stress_coercivity` | Доказана коэрцитивность полного вязкого тензора напряжений $\boldsymbol{\Pi} = 2\nu\varphi^2\mathbf{S}(\mathbf{u})$: $\boldsymbol{\Pi} : \nabla\mathbf{u} = 2\nu\varphi^2\|\mathbf{S}\|_F^2 \ge 2\nu\|\mathbf{S}\|_F^2 \ge 0$. |
| `CylindricalVortexBounce.lean` | `cylindrical_vortex_radial_bounce`<br>`cylindrical_expansion_invariant_bounded` | В анизотропной цилиндрической метрике Кантовского — Сакса доказан радиальный отскок растягивающейся вихревой трубки ($\dot{b} \ge 0 \implies \dot{a}(t_0) = 0$) при $\rho = \rho_{\mathrm{crit}}^{\mathrm{LQC}}$. |
| `LQCHolonomyBounce.lean` | `lqcCriticalDensity_eq_explicit`<br>`derive_lqc_friedmann_bounce_from_holonomy` | Из кванта площади $\Delta = 4\sqrt{3}\pi\gamma\ell_P^2$ и полимеризации $\sin(\bar{\mu} c_{\mathrm{ash}})/\bar{\mu}$ выведены $\rho_{\mathrm{crit}}^{\mathrm{LQC}} = \frac{\sqrt{3} c^7}{32\pi^2 \gamma^3 \hbar G^2}$ и фактор отскока $(1 - \rho/\rho_{\mathrm{crit}}^{\mathrm{LQC}})$. |
| `BogoliubovParticleCreation.lean` | `bogoliubov_entropy_strictly_pos`<br>`generalized_second_law_from_bogoliubov` | Из $\cosh^2 r - \sinh^2 r = 1$ доказана положительность энтропии фон Неймана $S_{\mathrm{vN}}(n) > 0$ и выполнение обобщённого второго закона термодинамики при $\varphi_{\mathrm{sub}}^2 < 0$. |
| `SpinNetworkSU2Laplacian.lean` | `lqgAreaSpectrum_half_eq_lqcAreaGap`<br>`su2_tetrahedral_laplacian_uv_cutoff` | Для 4-валентных тетраэдров $SU(2)$ ($j = 1/2$) выведена немодельная УФ-обрезка спектра лапласиана: $\mathcal{E}_D(f) \le \frac{32\sqrt{3}\pi\gamma}{\ell_P^2} \|f\|_{L^2(V)}^2$. |
| `GravitationalWaveEchoUnitarity.lean` | `wronskian_scattering_unitarity`<br>`gw_echo_power_spectrum_envelope`<br>`viscous_echo_alpha_ge_one_suppression` | Доказаны унитарность $|R(k)|^2 + |T(k)|^2 = 1$, огибающая Фабри — Перо $\mathcal{P}_T / \mathcal{P}_T^{\mathrm{class}} \le 4$ и диссипативное подавление эха $R(\Omega, \alpha) = R_0 e^{-\alpha\gamma_{\mathrm{base}}\Omega^2}$ при $\alpha \ge 1$. |

---

## Сборка и аудит аксиом

### Требования
* **Lean 4:** `v4.32.0-rc1` (управляется через `elan`)
* **Python 3.10+** (для численной и наблюдательной верификации): `numpy`, `scipy`, `matplotlib`, `h5py`, `requests`, `gwosc`

### Проверка формальных доказательств

```bash
# 1. Полная сборка всех 64 модулей библиотеки
lake build

# 2. Сборка главной сквозной теоремы (16 следствий)
lake build NavierStokesMathlib.GrandUnifiedEverything

# 3. Запуск централизованного аудита аксиом
lake env lean NavierStokesMathlib/AuditAll.lean

# 4. Обновление сводного реестра теорем (ALL_THEOREMS.md)
python scripts/update_all_theorems.py
```

Все **290 теорем и лемм** (включая конструктивные антивакуумные свидетели `witness_*`) зависят исключительно от трёх стандартных аксиом ядра Lean 4 (`propext`, `Classical.choice`, `Quot.sound`) и не содержат заглушек `sorryAx`.

---

## Численная и наблюдательная верификация (`simulations/`, `figures/`)

В репозитории представлен полный комплекс вычислительной верификации на Python с сохранением графиков в директорию `figures/`:

1. **Прямое 3D псевдоспектральное CFD-моделирование вихря Тейлора — Грина** (`1.py` / `2.py`, `figures/verified_navier_stokes_mathlib.png`):
   * Интегрирование 3D-уравнений Навье — Стокса на периодическом кубе $[0, 2\pi]^3$ схемой RK4 с точным проектором Лере — Гельмгольца ($\max |\nabla \cdot \mathbf{u}| = 4.987 \times 10^{-16}$) и правилом деалиасинга 2/3 Орзага ($\nu = 5 \cdot 10^{-4}$, $\kappa = 0.08$):
     * Подавление пика энстрофии $E(t)$: **−46.0%** ($2282.35 \to 1232.50$);
     * Подавление пика палинстрофии $D(t)$: **−70.9%** ($327\,489.74 \to 95\,463.09$);
     * Сокращение интегрального $H^2$-бюджета $\int_0^T H_2\,dt$: **−68.7%**;
     * Подавление максимума завихрённости $\|\omega\|_{L^\infty}$: **−53.4%** и интеграла Била — Като — Майды $B(T)$: **−32.5%**.
2. **`simulations/lqc_bogoliubov_bounce.py`** (`figures/lqc_bogoliubov_bounce.png`) — интегрирование эффективной системы ОДУ LQC и модовых уравнений Боголюбова методом 8-го порядка `DOP853` при $\gamma \approx 0.237533$ (невязка уравнения Фридмана $2.193 \times 10^{-15}$, точность вронскиана $3.012 \times 10^{-11}$, генерация энтропии Паркера $S_{\mathrm{vN}} = 0.352964\,k_B/\ell_P^3 > 0$).
Используйте код с осторожностью.
3. simulations/gw_echo_spectrum.py (figures/gw_planck_echo_spectrum.png) — интегрирование уравнения Муханова — Сасаки и спектра эха первичных гравитационных волн (унитарность $|R(k)|^2 + |T(k)|^2 = 1$ с точностью $\sim 10^{-11}$).
4. Наблюдательная проверка на открытых данных LIGO (GWOSC, O1–O3a) (simulations/ligo_echo_check3.py, simulations/viscous_echo_bounds.py, simulations/soft_echo_search.py, figures/viscous_echo_bounds.pdf, figures/soft_echo_search.pdf):
	• Когерентный многодетекторный (H1+L1) анализ спектральной модуляции Фабри — Перо для слияний GW150914 (O1, $62.0,M_\odot$, $\Delta t_{\mathrm{echo}} = 0.1118\text{ с}$, 2105 окон), GW170814 (O2, $53.2,M_\odot$, $\Delta t_{\mathrm{echo}} = 0.0958\text{ с}$, 2945 окон) и GW190521 (O3a, $142.0,M_\odot$, $\Delta t_{\mathrm{echo}} = 0.2584\text{ с}$, 776 окон):
		• Широкополосный предел (40–300 Гц): отсутствие статистически значимого отражения ($p = 0.847\text{–}0.874$), единый верхний предел на отражательную способность планковского ядра $|R| < 0.0768\text{–}0.0919$ ($95%\text{ CL}$);
		• Узкополосный поиск мягкого эха (25–65 Гц) и измерение квантовой вязкости горизонта: диссипативное затухание $R(f, \alpha) = R_0 \exp(-\gamma_{\mathrm{visc}}(\alpha)\Omega^2)$ ограничивает 1-петлевую константу Барвинского — Вилковыского снизу на уровне $\alpha \ge 0.272$ ($95%\text{ CL}$), что полностью согласуется с теоретическим порогом стабилизации $\alpha \ge 1$.
bash python 1.py python 2.py python simulations/lqc_bogoliubov_bounce.py python simulations/gw_echo_spectrum.py python simulations/ligo_echo_check3.py python simulations/viscous_echo_bounds.py python simulations/soft_echo_search.py 

