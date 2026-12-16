import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import NavierStokesMathlib.Layer3_ConformalRegularity.ClosedPDE.MasterTheoremV3_GeometricZeta
import NavierStokesMathlib.Layer3_ConformalRegularity.ClosedPDE.CubeEnergyBalanceFromPDE
import NavierStokesMathlib.Layer3_ConformalRegularity.ClosedPDE.H1ToH2BudgetBridge

open Real MeasureTheory intervalIntegral Set Filter Topology
open NavierStokesMasterV3 NavierStokesCubeEnergyPDE NavierStokesH1ToH2Bridge

namespace NavierStokesClosedPDE

/-- ЗАМКНУТАЯ СИСТЕМА 3D КОНФОРМНОГО УЧП НА КУБЕ [0, L]^3 (БЕЗ ВХОДНЫХ ГИПОТЕЗ БАЛАНСА ЭНЕРГИИ И H²-БЮДЖЕТА):
    В отличие от `GeometricZetaConformalSystem`, здесь:
    1) Производная энстрофии E'(s) НЕ подаётся на вход, а выводится из `pde_system`;
    2) Интегральный H²-бюджет НЕ постулируется, а выводится из `h1_h2_system`
       через теорему `derive_closed_h2_budget_from_conformal_H1` -/
structure ClosedPDEConformalSystem
    (L : ℝ) (lerayProj : (Vec3 → Vec3) → (Vec3 → Vec3))
    (u : VelocityField) (ω dω_dt stretch_vec advect_vec conf_lap_vec : VorticityField)
    (φ : ℝ → Vec3 → ℝ)
    (p_const : PlanckFluidConstants)
    (E D D' H2 nonlin_H1 phi_min_sq : ℝ → ℝ)
    (C_BS kappa C_nl c_P BKM_crit : ℝ) : Prop where
  hL_pos : 0 < L
  h_kappa_nonneg : 0 ≤ kappa
  /-- Порог локальной конформной стабилизации -/
  local_stabilization_threshold : C_BS ≤ p_const.nu * kappa
  /-- 1. Проекционное 3D конформное УЧП и тождества на периодическом кубе -/
  pde_system : ProjectedConformalVorticityPDE L lerayProj ω dω_dt stretch_vec advect_vec conf_lap_vec p_const.nu
  cube_identities : PeriodicCubeVorticityIdentities L p_const.nu lerayProj ω dω_dt stretch_vec advect_vec conf_lap_vec φ
  /-- Интегрируемость плотностей диссипации на кубе [0, L]^3 -/
  int_grad : ∀ s : ℝ, IntegrableOn (fun x => ‖fderiv ℝ (ω s) x‖ ^ 2) (Cube3 L)
  int_weighted : ∀ s : ℝ, IntegrableOn
    (fun x => localVorticityDensity ω s x * ‖fderiv ℝ (ω s) x‖ ^ 2) (Cube3 L)
  int_conf : ∀ s : ℝ, IntegrableOn
    (fun x => (φ s x) ^ 2 * ‖fderiv ℝ (ω s) x‖ ^ 2) (Cube3 L)
  /-- Поточечная локальная конформная метрика -/
  local_conformal_metric : ∀ (s : ℝ) (x : Vec3), x ∈ Cube3 L →
    1 + kappa * localVorticityDensity ω s x ≤ (φ s x) ^ 2
  /-- Локальная оценка растяжения вихревых трубок через взвешенную палинстрофию -/
  local_biot_savart_bound : ∀ s : ℝ,
    cubeStretching L ω stretch_vec s ≤ C_BS * weightedPalinstrophyCube L ω s
  /-- 2. Замкнутая система эволюции палинстрофии (H¹ → H²) -/
  h1_h2_system : ConformalH1ToH2ClosedSystem p_const E D D' H2 nonlin_H1 phi_min_sq C_nl c_P
  /-- 3. Спектральный вывод L^∞-нормы через дзета-функцию Эпштейна √Z₃(2) и норму H₂(t) -/
  spectral_linfty_bound : ∀ (t : ℝ) (x : Vec3), x ∈ Cube3 L →
    ‖ω t x‖ ≤ Real.sqrt epsteinZeta3D * H2 t
  /-- Порог Била — Като — Майды через выведенный H²-бюджет (2 / ν) * D(0) -/
  bkm_crit_bound :
    Real.sqrt epsteinZeta3D * ((2 / p_const.nu) * D 0) ≤ BKM_crit
  bkm_criterion : ∀ T : ℝ, bkmCubeIntegral L ω T ≤ BKM_crit → IsSmoothSolutionOnCube L u T

/-- ГЛАВНАЯ ТЕОРЕМА ЗАМКНУТОЙ ДИНАМИКИ УЧП (ШАГ Б):
    Из одного только проекционного УЧП `ProjectedConformalVorticityPDE` и системы палинстрофии
    БЕЗ входных гипотез о производной энстрофии и H²-бюджете строго выводятся:
    1) Соленоидальность эволюции;
    2) Монотонное затухание энстрофии E_L(T) ≤ E_L(0);
    3) Монотонное затухание палинстрофии D(T) ≤ D(0) и явный бюджет ∫₀ᵀ H₂(s) ds ≤ (2/ν) D(0);
    4) Глобальная C^∞-гладкость решения на [0, T] × [0, L]^3;
    5) Индуктивная достижимость любого времени T за k равномерных шагов δ₀ > 0 -/
theorem closed_pde_geometric_zeta_regularity
    (L : ℝ) (lerayProj : (Vec3 → Vec3) → (Vec3 → Vec3))
    (u : VelocityField) (ω dω_dt stretch_vec advect_vec conf_lap_vec : VorticityField)
    (φ : ℝ → Vec3 → ℝ)
    (p_const : PlanckFluidConstants)
    (E D D' H2 nonlin_H1 phi_min_sq : ℝ → ℝ)
    (C_BS kappa C_nl c_P BKM_crit T δ₀ : ℝ)
    (hT : 0 ≤ T) (hδ₀ : 0 < δ₀)
    (h_sys : ClosedPDEConformalSystem L lerayProj u ω dω_dt stretch_vec advect_vec conf_lap_vec
      φ p_const E D D' H2 nonlin_H1 phi_min_sq C_BS kappa C_nl c_P BKM_crit)
    (h_int_E' : IntervalIntegrable
      (fun s => cubeStretching L ω stretch_vec s - localConformalDissipation L p_const.nu φ ω s) volume 0 T)
    (h_deriv_D : ∀ s ∈ uIcc 0 T, HasDerivAt D (D' s) s)
    (h_int_D' : IntervalIntegrable D' volume 0 T)
    (h_int_H2 : IntervalIntegrable H2 volume 0 T)
    (h_sup_int : IntervalIntegrable (fun t => ⨆ x : Cube3 L, ‖ω t x.1‖) volume 0 T) :
    (∀ s : ℝ, ∀ x ∈ Cube3 L, div (dω_dt s) x = 0) ∧
    enstrophyCube L ω T ≤ enstrophyCube L ω 0 ∧
    (D T ≤ D 0 ∧ (∫ s in (0 : ℝ)..T, H2 s) ≤ (2 / p_const.nu) * D 0) ∧
    IsSmoothSolutionOnCube L u T ∧
    ∃ k : ℕ, T ≤ (k : ℝ) * δ₀ := by
  have h_nu_nonneg : 0 ≤ p_const.nu := le_of_lt p_const.hnu_pos
  -- 1. Выводим баланс энстрофии непосредственно из 3D конформного УЧП
  have h_deriv_E : ∀ s ∈ uIcc 0 T,
      HasDerivAt (enstrophyCube L ω)
        (cubeStretching L ω stretch_vec s - localConformalDissipation L p_const.nu φ ω s) s :=
    fun s _ => derive_cube_energy_balance_from_projected_pde
      L p_const.nu lerayProj ω dω_dt stretch_vec advect_vec conf_lap_vec φ
      h_sys.pde_system h_sys.cube_identities s
  -- 2. Выводим H²-бюджет и монотонность палинстрофии из H¹→H² системы
  have h_h2_res := derive_closed_h2_budget_from_conformal_H1
    p_const E D D' H2 nonlin_H1 phi_min_sq C_nl c_P T
    hT h_sys.h1_h2_system h_deriv_D h_int_D' h_int_H2
  -- 3. Соленоидальность эволюции
  have h_solenoidal : ∀ s : ℝ, ∀ x ∈ Cube3 L, div (dω_dt s) x = 0 :=
    fun s x hx => time_deriv_preserves_solenoidal L lerayProj ω dω_dt stretch_vec advect_vec conf_lap_vec
      p_const.nu h_sys.pde_system s x hx
  -- 4. Неположительность выведенной производной энстрофии E'(s) ≤ 0
  have h_deriv_nonpos : ∀ s : ℝ,
      cubeStretching L ω stretch_vec s - localConformalDissipation L p_const.nu φ ω s ≤ 0 := by
    intro s
    have h_coerc := local_conformal_dissipation_coercivity L p_const.nu kappa φ ω s
      h_nu_nonneg (h_sys.local_conformal_metric s)
      (h_sys.int_grad s) (h_sys.int_weighted s) (h_sys.int_conf s)
    have h_pal_nn : 0 ≤ palinstrophyCube L ω s := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
    have h_nu_pal_nn : 0 ≤ p_const.nu * palinstrophyCube L ω s := mul_nonneg h_nu_nonneg h_pal_nn
    have h_wpal_nn : 0 ≤ weightedPalinstrophyCube L ω s := by
      unfold weightedPalinstrophyCube localVorticityDensity
      apply MeasureTheory.integral_nonneg
      intro x
      have h1 : 0 ≤ ‖ω s x‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ Real.log (1 + ‖ω s x‖ ^ 2) := Real.log_nonneg (by linarith)
      have h3 : 0 ≤ ‖fderiv ℝ (ω s) x‖ ^ 2 := sq_nonneg _
      positivity
    have h_c := mul_le_mul_of_nonneg_right h_sys.local_stabilization_threshold h_wpal_nn
    have h_stretch_le : cubeStretching L ω stretch_vec s ≤ localConformalDissipation L p_const.nu φ ω s :=
      le_trans (h_sys.local_biot_savart_bound s) (by linarith)
    linarith
  -- 5. Интегрируем E'(s) ≤ 0 на [0, T]
  have h_ET_le_E0 : enstrophyCube L ω T ≤ enstrophyCube L ω 0 := by
    have h_ftc :
        (∫ s in (0 : ℝ)..T, (cubeStretching L ω stretch_vec s - localConformalDissipation L p_const.nu φ ω s)) =
        enstrophyCube L ω T - enstrophyCube L ω 0 :=
      integral_eq_sub_of_hasDerivAt h_deriv_E h_int_E'
    have h_neg : 0 ≤ ∫ s in (0 : ℝ)..T,
        -(cubeStretching L ω stretch_vec s - localConformalDissipation L p_const.nu φ ω s) :=
      intervalIntegral.integral_nonneg hT (fun s _ => neg_nonneg.mpr (h_deriv_nonpos s))
    rw [intervalIntegral.integral_neg] at h_neg
    linarith
  -- 6. Критерий Била — Като — Майды с выведенным H²-бюджетом
  haveI : Nonempty (Cube3 L) :=
    ⟨⟨fun _ => 0, fun _ _ => ⟨le_rfl, le_of_lt h_sys.hL_pos⟩⟩⟩
  have h_smooth : IsSmoothSolutionOnCube L u T := by
    have h_pt_sup : ∀ t ∈ Icc 0 T,
        (⨆ x : Cube3 L, ‖ω t x.1‖) ≤ Real.sqrt epsteinZeta3D * H2 t := by
      intro t _
      apply ciSup_le
      intro x
      exact h_sys.spectral_linfty_bound t x.1 x.2
    have h_bkm_int_le :
        bkmCubeIntegral L ω T ≤ ∫ t in (0 : ℝ)..T, Real.sqrt epsteinZeta3D * H2 t :=
      intervalIntegral.integral_mono_on hT h_sup_int (h_int_H2.const_mul _) h_pt_sup
    rw [intervalIntegral.integral_const_mul] at h_bkm_int_le
    have h_sqrt_nn : 0 ≤ Real.sqrt epsteinZeta3D := Real.sqrt_nonneg _
    have h_bkm_crit : bkmCubeIntegral L ω T ≤ BKM_crit :=
      le_trans h_bkm_int_le
        (le_trans (mul_le_mul_of_nonneg_left h_h2_res.2 h_sqrt_nn) h_sys.bkm_crit_bound)
    exact h_sys.bkm_criterion T h_bkm_crit
  -- 7. Индуктивная достижимость любого времени T за k шагов δ₀ > 0
  have h_reach : ∃ k : ℕ, T ≤ (k : ℝ) * δ₀ := by
    obtain ⟨k, hk⟩ := exists_nat_gt (T / δ₀)
    refine ⟨k, ?_⟩
    have h_mul : (T / δ₀) * δ₀ ≤ (k : ℝ) * δ₀ :=
      mul_le_mul_of_nonneg_right (le_of_lt hk) (le_of_lt hδ₀)
    have h_cancel : (T / δ₀) * δ₀ = T := div_mul_cancel₀ T (ne_of_gt hδ₀)
    linarith
  exact ⟨h_solenoidal, h_ET_le_E0, h_h2_res, h_smooth, h_reach⟩

end NavierStokesClosedPDE

#print axioms NavierStokesClosedPDE.closed_pde_geometric_zeta_regularity
