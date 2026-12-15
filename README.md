
NavierStokesMathlib

Формальная верификация в Lean 4 / Mathlib локальной конформно-планковской регуляризации трёхмерной несжимаемой гидродинамики, голономного отскока петлевой квантовой космологии (LQC) и субпланковских моделей из первых принципов




О проекте

NavierStokesMathlib — это иерархическая библиотека машинно-верифицированных доказательств в интерактивном доказателе теорем Lean 4 (на базе Mathlib, без использования аксиомы sorryAx или пользовательских аксиом: 61 модуль, 271 теорема и лемма, 10 083 чистых строк кода).
Проект формализует локальную конформно-планковскую регуляризацию трёхмерных уравнений Навье — Стокса на периодическом кубе \([0, L]^3\) как длинноволновый эффективный предел релятивистской гидродинамики \(\nabla_\mu T^{\mu\nu} = 0\), термодинамики горизонтов Вальда и петлевой квантовой гравитации (LQG/LQC):
• Конструктивный анализ (Слои 1–2): с нуля доказаны сходимость 3D-дзета-ряда Эпштейна \(Z_3(2) = \sum_{k \neq 0} \vert{}k\vert{}^{-4} < \infty\), точное неравенство Пуанкаре на кубе \([0, L]^3\) (\(c_P = 1/L^2\)), идемпотентность конструктивного проектора Лере — Гельмгольца и равномерная сходимость галёркинских рядов Фурье.
• Коэрцитивность полного тензора деформаций и глобальная регулярность (Слой 3): доказаны коэрцитивность полного симметричного тензора вязких напряжений \(\boldsymbol{\Pi} = 2\nu\varphi^2\mathbf{S}(\mathbf{u})\) (SymmetricStrainDissipation.lean), замыкание H¹ → H²-бюджета и условная \(C^{\infty }\)-гладкость через критерий Била — Като — Майды (MasterTheoremV3_GeometricZeta.lean).
• Вывод из первых принципов (Слой 4):
	• Перенормировка вязкости \(\nu_{\mathrm{eff}} = \nu \varphi^2(\vert{}\omega\vert{})\) выведена из вариационной производной 1-петлевого лагранжиана Вальда \(\partial\mathcal{L}_{\mathrm{Wald}}/\partial R\), предела Ковтуна — Сона — Старинца \(\eta/s = \hbar/(4\pi k_B)\) и уравнения Райчаудхури (WaldEntropyViscosity.lean, RelativisticFluidGravityLimit.lean);
	• Уравнение отскока выведено из голономной полимеризации связности Аштекара и минимального кванта площади \(\Delta = 4\sqrt{3}\pi\gamma\ell_P^2\) (LQCHolonomyBounce.lean), а также обобщено на растягивающуюся цилиндрическую вихревую трубку в метрике Кантовского — Сакса (\(\dot{b} \ge 0 \implies \dot{a}(t_0) = 0\), CylindricalVortexBounce.lean);
	• Планковская интегральная граница ядра Био — Савара \(4\pi(L - \ell_P)\) выведена из радиального обрезания ядра на радиусе отскока (BiotSavartPlanckCutoff.lean);
	• Квантование спектра субпланковского лапласиана привязано к операторам площади спиновых сетей SU(2) (SpinNetworkSU2Laplacian.lean), обобщённый второй закон термодинамики при фазовой инверсии (\(\varphi_{\mathrm{sub}}^2 < 0\)) выведен из преобразования Боголюбова (BogoliubovParticleCreation.lean), а унитарность рассеяния Муханова — Сасаки (\(\vert{}R(k)\vert{}^2 + \vert{}T(k)\vert{}^2 = 1\)) доказана в GravitationalWaveEchoUnitarity.lean.
Все 4 слоя объединены в единую сквозную теорему grand_unified_all_layers_theorem (13 сквозных следствий) с конструктивным антивакуумным свидетелем witness_grand_unified_all_layers в файле GrandUnifiedEverything.lean.

Четырёхслойная архитектура репозитория



Ключевые модули вывода из первых принципов


Модуль	Главные теоремы	Математический и физический результат
WaldEntropyViscosity.lean	hasDerivAt_waldOneLoopLagrangian
derive_viscosity_renorm_from_wald_kss
derive_conformal_viscosity_from_wald_entropy	Из производной лагранжиана Вальда \(\partial\mathcal{L}_{\mathrm{Wald}}/\partial R = \varphi^2\) и предела КСС \(\eta/s = \hbar/(4\pi k_B)\) выведена эффективная вязкость \(\nu_{\mathrm{eff}} = \nu\varphi^2(\vert{}\omega\vert{})\).
BiotSavartPlanckCutoff.lean	biotSavartRadialCutoffIntegral_eq
biotSavartCutoff_le_planck_bound	Из геометрического отскока \(a(t) \ge \ell_P\) выведена строгая интегральная граница ядра Био — Савара: \(\int_{a(t)}^L 4\pi r^2 r^{-2}\,dr = 4\pi(L - a) \le 4\pi(L - \ell_P)\).
SymmetricStrainDissipation.lean	strain_double_dot_grad_eq_norm_sq
conformal_symmetric_stress_coercivity	Доказана коэрцитивность полного вязкого тензора напряжений \(\boldsymbol{\Pi} = 2\nu\varphi^2\mathbf{S}(\mathbf{u})\): \(\boldsymbol{\Pi} : \nabla\mathbf{u} = 2\nu\varphi^2\Vert{}\mathbf{S}\Vert{}_F^2 \ge 2\nu\Vert{}\mathbf{S}\Vert{}_F^2 \ge 0\).
CylindricalVortexBounce.lean	cylindrical_vortex_radial_bounce
cylindrical_expansion_invariant_bounded	В анизотропной цилиндрической метрике Кантовского — Сакса доказан радиальный отскок растягивающейся вихревой трубки (\(\dot{b} \ge 0 \implies \dot{a}(t_0) = 0\)) при \(\rho = \rho_{\mathrm{crit}}^{\mathrm{LQC}}\).
LQCHolonomyBounce.lean	lqcCriticalDensity_eq_explicit
derive_lqc_friedmann_bounce_from_holonomy	Из кванта площади \(\Delta = 4\sqrt{3}\pi\gamma\ell_P^2\) и полимеризации \(\sin(\bar{\mu} c_{\mathrm{ash}})/\bar{\mu}\) выведены \(\rho_{\mathrm{crit}}^{\mathrm{LQC}} = \frac{\sqrt{3} c^7}{32\pi^2 \gamma^3 \hbar G^2}\) и фактор отскока \((1 - \rho/\rho_{\mathrm{crit}}^{\mathrm{LQC}})\).
BogoliubovParticleCreation.lean	bogoliubov_entropy_strictly_pos
generalized_second_law_from_bogoliubov	Из \(\cosh^2 r - \sinh^2 r = 1\) доказана положительность энтропии фон Неймана \(S_{\mathrm{vN}}(n) > 0\) и выполнение обобщённого второго закона термодинамики при \(\varphi_{\mathrm{sub}}^2 < 0\).
SpinNetworkSU2Laplacian.lean	lqgAreaSpectrum_half_eq_lqcAreaGap
su2_tetrahedral_laplacian_uv_cutoff	Для 4-валентных тетраэдров SU(2) (j = 1/2) выведена немодельная УФ-обрезка спектра лапласиана: \(\mathcal{E}_D(f) \le \frac{32\sqrt{3}\pi\gamma}{\ell_P^2} \Vert{}f\Vert{}_{L^2(V)}^2\).
GravitationalWaveEchoUnitarity.lean	wronskian_scattering_unitarity
gw_echo_power_spectrum_envelope	Из сохранения вронскиана уравнения Муханова — Сасаки доказана унитарность \(\vert{}R(k)\vert{}^2 + \vert{}T(k)\vert{}^2 = 1\) и огибающая Фабри — Перо \(\mathcal{P}_T / \mathcal{P}_T^{\mathrm{class}} \le 4\).


Сборка и аудит аксиом


Требования

• Lean 4: v4.32.0-rc1 (управляется через elan)
• Python 3.10+ (для численной верификации): numpy, scipy, matplotlib

Проверка формальных доказательств

bash
# 1. Полная сборка всех 61 модулей библиотеки
lake build

# 2. Сборка главной сквозной теоремы (13 следствий)
lake build NavierStokesMathlib.GrandUnifiedEverything

# 3. Запуск централизованного аудита аксиом
lake env lean NavierStokesMathlib/AuditAll.lean

# 4. Обновление сводного реестра теорем (ALL_THEOREMS.md)
python scripts/update_all_theorems.py
Используйте код с осторожностью.
Все 271 теорема и лемма (включая конструктивные антивакуумные свидетели witness_*) зависят исключительно от трёх стандартных аксиом ядра Lean 4 (propext, Classical.choice, Quot.sound) и не содержат заглушек sorryAx.

Численная верификация (simulations/)

В репозитории представлен полный комплекс вычислительной верификации на Python:
1. Прямое 3D псевдоспектральное CFD-моделирование вихря Тейлора — Грина (1.py / 2.py, figures/verified_navier_stokes_mathlib.png):
	• Интегрирование 3D-уравнений Навье — Стокса на периодическом кубе \([0, 2\pi]^3\) схемой RK4 с точным проектором Лере — Гельмгольца (\(\max \vert{}\nabla \cdot \mathbf{u}\vert{} = 4.987 \times 10^{-16}\)) и правилом деалиасинга 2/3 Орзага (ν = 5 ⋅ 10⁻⁴, κ = 0.08):
		• Подавление пика энстрофии E(t): −46.0% (2282.35 → 1232.50);
		• Подавление пика палинстрофии D(t): −70.9% (327 489.74 → 95 463.09);
		• Сокращение интегрального H²-бюджета \(\int_0^T H_2\,dt\): −68.7%;
		• Подавление максимума завихрённости \(\Vert{}\omega\Vert{}_{L^\infty}\): −53.4% и интеграла Била — Като — Майды B(T): −32.5%.
2. simulations/lqc_bogoliubov_bounce.py (figures/lqc_bogoliubov_bounce.png) — интегрирование эффективной системы ОДУ LQC и модовых уравнений Боголюбова методом 8-го порядка DOP853 при γ ≈ 0.237533 (невязка уравнения Фридмана 2.193 × 10⁻¹⁵, точность вронскиана 3.012 × 10⁻¹¹, генерация энтропии Паркера \(S_{\mathrm{vN}} = 0.352964\,k_B/\ell_P^3 > 0\)).
3. simulations/gw_echo_spectrum.py (figures/gw_planck_echo_spectrum.png) — интегрирование уравнения Муханова — Сасаки и спектра эха первичных гравитационных волн (унитарность \(\vert{}R(k)\vert{}^2 + \vert{}T(k)\vert{}^2 = 1\) с точностью ~ 10⁻¹¹).
bash
python 1.py
python 2.py
python simulations/lqc_bogoliubov_bounce.py
python simulations/gw_echo_spectrum.py
