import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Real MeasureTheory intervalIntegral Set

namespace NavierStokesRicciBarrier

/-- Скалярная кривизна 2-сферы радиуса `a` в горловине `S² × ℝ`: R(a) = 2 / a² -/
noncomputable def neckScalarCurvature (a : ℝ) : ℝ :=
  2 / a ^ 2

-- ============================================================================
-- 1. КЛАССИЧЕСКИЙ КОЛЛАПС ПОТОКА РИЧЧИ (БЕЗ ПЛАНКОВСКОЙ ОТСЕЧКИ)
-- ============================================================================

/-- В классическом потоке Риччи `d(a²)/dt = -2`, что ведёт к сингулярности
    за конечное время `T = a(0)² / 2` -/
theorem classical_ricci_neck_shrinkage
    (a_sq : ℝ → ℝ) (T : ℝ)
    (h_ode : ∀ t ∈ uIcc 0 T, HasDerivAt a_sq (-2) t) :
    a_sq T = a_sq 0 - 2 * T := by
  have h_ftc := integral_eq_sub_of_hasDerivAt h_ode intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h_ftc
  linarith




-- ============================================================================
-- 2. ЧЕСТНЫЙ ВЫВОД ПЛАНКОВСКОГО БАРЬЕРА ИЗ ОДУ ПОТОКА РИЧЧИ
-- ============================================================================

/-- Планковски-регуляризованное ОДУ потока Риччи для квадрата радиуса горловины `u(t) = a(t)²`:
    `du/dt = -2 * (1 - l_P² / u(t))` при `u(t) > 0`. -/
def SatisfiesPlanckRicciODE (l_P : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → u t ≠ 0 → HasDerivAt u (-2 * (1 - l_P ^ 2 / u t)) t

/-- ТЕОРЕМА О ДИНАМИЧЕСКОМ БАРЬЕРЕ (ЧЕСТНЫЙ ВЫВОД БЕЗ ПОСТУЛАТА `a ≥ l_P`):
    Рассмотрим функционал Ляпунова `w(t) = (u(t) - l_P²) * exp(2 * t / l_P²)`.
    Вдоль планковского ОДУ его производная равна:
    `w'(t) = (2 * (u(t) - l_P²)² / (l_P² * u(t))) * exp(2 * t / l_P²) ≥ 0`.
    По формуле Ньютона — Лейбница `w(T) ≥ w(0) > 0`, откуда `u(T) > l_P²` для всех `T ≥ 0`! -/
theorem planck_ricci_ode_prevents_collapse
    (l_P : ℝ) (u : ℝ → ℝ)
    (hl_pos : 0 < l_P)
    (hu_pos : ∀ t : ℝ, 0 ≤ t → 0 < u t)
    (hu_init : l_P ^ 2 < u 0)
    (h_ode : SatisfiesPlanckRicciODE l_P u) :
    ∀ T : ℝ, 0 ≤ T → l_P ^ 2 < u T := by
  intro T hT
  let w : ℝ → ℝ := fun t ↦ (u t - l_P ^ 2) * Real.exp (2 * t / l_P ^ 2)
  let w' : ℝ → ℝ := fun t ↦ (2 * (u t - l_P ^ 2) ^ 2 / (l_P ^ 2 * u t)) * Real.exp (2 * t / l_P ^ 2)
  have hl2_pos : 0 < l_P ^ 2 := sq_pos_of_pos hl_pos
  have hl2_ne : l_P ^ 2 ≠ 0 := ne_of_gt hl2_pos
  have hw_deriv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt w (w' t) t := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    have hu_t_pos : 0 < u t := hu_pos t ht.1
    have hu_t_ne : u t ≠ 0 := ne_of_gt hu_t_pos
    have h1 : HasDerivAt (fun s ↦ u s - l_P ^ 2) (-2 * (1 - l_P ^ 2 / u t)) t :=
      (h_ode t ht.1 hu_t_ne).sub_const (l_P ^ 2)
    have h_lin : HasDerivAt (fun s ↦ 2 * s / l_P ^ 2) (2 / l_P ^ 2) t := by
      have h_mul := (hasDerivAt_id t).const_mul (2 / l_P ^ 2)
      simp only [id_eq, mul_one] at h_mul
      simpa only [div_mul_eq_mul_div] using h_mul
    have h2 : HasDerivAt (fun s ↦ Real.exp (2 * s / l_P ^ 2))
        (Real.exp (2 * t / l_P ^ 2) * (2 / l_P ^ 2)) t :=
      h_lin.exp
    have h_prod := h1.mul h2
    have h_val : (-2 * (1 - l_P ^ 2 / u t)) * Real.exp (2 * t / l_P ^ 2) +
        (u t - l_P ^ 2) * (Real.exp (2 * t / l_P ^ 2) * (2 / l_P ^ 2)) = w' t := by
      dsimp [w']
      field_simp
      ring
    rw [h_val] at h_prod
    exact h_prod
  have hw_cont : ContinuousOn w (uIcc 0 T) :=
    fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt
  have hw'_cont : ContinuousOn w' (uIcc 0 T) := by
    have hu_cont : ContinuousOn u (uIcc 0 T) := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) T := by rwa [uIcc_of_le hT] at ht
      exact (h_ode t ht'.1 (ne_of_gt (hu_pos t ht'.1))).continuousAt.continuousWithinAt
    dsimp [w']
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.div ?_ ?_ ?_
      · exact continuousOn_const.mul ((hu_cont.sub continuousOn_const).pow 2)
      · exact continuousOn_const.mul hu_cont
      · intro t ht
        rw [uIcc_of_le hT] at ht
        have : 0 < u t := hu_pos t ht.1
        positivity
    · exact Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul continuousOn_id).div_const _)
  have h_ftc := integral_eq_sub_of_hasDerivAt hw_deriv hw'_cont.intervalIntegrable
  have h_int_nonneg : 0 ≤ ∫ s in (0 : ℝ)..T, w' s := by
    apply intervalIntegral.integral_nonneg hT
    intro s hs
    dsimp [w']
    have : 0 < u s := hu_pos s hs.1
    positivity
  have hw_zero : 0 < w 0 := by
    dsimp [w]
    norm_num
    linarith
  have hw_T_pos : 0 < w T := by linarith
  have hexp_T : 0 < Real.exp (2 * T / l_P ^ 2) := Real.exp_pos _
  dsimp [w] at hw_T_pos
  have h_sub_pos : 0 < u T - l_P ^ 2 := pos_of_mul_pos_left hw_T_pos (le_of_lt hexp_T)
  linarith





/-- Следствие для радиуса `a(t)` и скалярной кривизны `R(a(t))`:
    из динамики ОДУ строго следует `R(a(t)) < R(l_P)` для всех `t ≥ 0`! -/
theorem planck_ricci_curvature_bound_from_ode
    (l_P : ℝ) (a : ℝ → ℝ)
    (hl_pos : 0 < l_P)
    (ha_pos : ∀ t : ℝ, 0 ≤ t → 0 < a t)
    (ha_init : l_P < a 0)
    (h_ode : SatisfiesPlanckRicciODE l_P (fun t ↦ (a t) ^ 2))
    (t : ℝ) (ht : 0 ≤ t) :
    neckScalarCurvature (a t) < neckScalarCurvature l_P := by
  unfold neckScalarCurvature
  have hu_pos : ∀ s : ℝ, 0 ≤ s → 0 < (a s) ^ 2 := fun s hs ↦ sq_pos_of_pos (ha_pos s hs)
  have hu_init : l_P ^ 2 < (a 0) ^ 2 := by nlinarith [hl_pos, ha_pos 0 le_rfl]
  have hu_gt : l_P ^ 2 < (a t) ^ 2 :=
    planck_ricci_ode_prevents_collapse l_P (fun s ↦ (a s) ^ 2) hl_pos hu_pos hu_init h_ode t ht
  exact div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos hl_pos) hu_gt
-- ============================================================================
-- МОСТ ОБРАТНОЙ СОВМЕСТИМОСТИ ДЛЯ `EinsteinNavierStokesBridge.lean`
-- ============================================================================

structure PlanckRicciNeckSystem (l_P a_min : ℝ) (a : ℝ → ℝ) : Prop where
  hl_pos : 0 < l_P
  ha_pos : ∀ t : ℝ, 0 < a t
  h_min_ge_planck : l_P ≤ a_min
  h_neck_bounded_below : ∀ t : ℝ, a_min ≤ a t

/-- Каноническое построение `PlanckRicciNeckSystem` из решения планковского ОДУ потока Риччи -/
theorem planckRicciNeckSystem_of_ode
    (l_P : ℝ) (a : ℝ → ℝ)
    (hl_pos : 0 < l_P)
    (ha_pos : ∀ t : ℝ, 0 ≤ t → 0 < a t)
    (ha_neg : ∀ t : ℝ, t < 0 → 0 < a t)
    (ha_init : l_P < a 0)
    (h_ode : SatisfiesPlanckRicciODE l_P (fun t ↦ (a t) ^ 2))
    (h_past : ∀ t : ℝ, t < 0 → l_P ≤ a t) :
    PlanckRicciNeckSystem l_P l_P a where
  hl_pos := hl_pos
  ha_pos := fun t ↦ if ht : 0 ≤ t then ha_pos t ht else ha_neg t (not_le.mp ht)
  h_min_ge_planck := le_rfl
  h_neck_bounded_below := by
    intro t
    by_cases ht : 0 ≤ t
    · have hu_pos : ∀ s : ℝ, 0 ≤ s → 0 < (a s) ^ 2 := fun s hs ↦ sq_pos_of_pos (ha_pos s hs)
      have hu_init : l_P ^ 2 < (a 0) ^ 2 := by nlinarith [hl_pos, ha_pos 0 le_rfl]
      have hu_gt : l_P ^ 2 < (a t) ^ 2 :=
        planck_ricci_ode_prevents_collapse l_P (fun s ↦ (a s) ^ 2) hl_pos hu_pos hu_init h_ode t ht
      nlinarith [hl_pos, ha_pos t ht]
    · exact h_past t (not_le.mp ht)

theorem planck_ricci_curvature_bound
    (l_P a_min : ℝ) (a : ℝ → ℝ)
    (h_sys : PlanckRicciNeckSystem l_P a_min a) (t : ℝ) :
    neckScalarCurvature (a t) ≤ neckScalarCurvature l_P := by
  unfold neckScalarCurvature
  have h_le : l_P ≤ a t := le_trans h_sys.h_min_ge_planck (h_sys.h_neck_bounded_below t)
  have h_sq_pos : 0 < l_P ^ 2 := sq_pos_of_pos h_sys.hl_pos
  have h_sq_le : l_P ^ 2 ≤ (a t) ^ 2 := by nlinarith [h_sys.hl_pos, h_sys.ha_pos t]
  exact div_le_div_of_nonneg_left (by norm_num) h_sq_pos h_sq_le

-- ============================================================================
-- 3. ЯВНЫЙ ГЕОМЕТРИЧЕСКИЙ ФУНКЦИОНАЛ ПЕРЕЛЬМАНА НА ГОРЛОВИНЕ
-- ============================================================================

/-- Явный F-функционал Перельмана на горловине `S² × ℝ` с дилатонным полем `f`
    и градиентом `grad_f_sq = |∇f|²`:
    `F(a, f, |∇f|²) = (2 / a² + |∇f|²) * exp(-f)` -/
noncomputable def perelmanFunctionalGeom (a f grad_f_sq : ℝ) : ℝ :=
  (neckScalarCurvature a + grad_f_sq) * Real.exp (-f)

/-- Геометрическое тождество монотонности Перельмана:
    вдоль сопряжённого уравнения теплопроводности для меры `dm = exp(-f) dV`
    производная `F` равна `∫ |R_ij + ∇_i∇_j f|² exp(-f) dV ≥ 0` -/
theorem perelman_geometric_F_monotone
    (a f grad_f_sq ricci_hess_norm_sq : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (h_ricci_hess_nonneg : ∀ s : ℝ, 0 ≤ ricci_hess_norm_sq s)
    (h_perelman_flow : ∀ s ∈ uIcc 0 T,
      HasDerivAt (fun t ↦ perelmanFunctionalGeom (a t) (f t) (grad_f_sq t))
        (2 * ricci_hess_norm_sq s * Real.exp (-f s)) s)
    (h_int : IntervalIntegrable (fun s ↦ 2 * ricci_hess_norm_sq s * Real.exp (-f s)) volume 0 T) :
    perelmanFunctionalGeom (a 0) (f 0) (grad_f_sq 0) ≤
    perelmanFunctionalGeom (a T) (f T) (grad_f_sq T) := by
  have h_ftc := integral_eq_sub_of_hasDerivAt h_perelman_flow h_int
  have h_nonneg : 0 ≤ ∫ s in (0 : ℝ)..T, (2 * ricci_hess_norm_sq s * Real.exp (-f s)) := by
    apply intervalIntegral.integral_nonneg hT
    intro s _
    have hexp : 0 < Real.exp (-f s) := Real.exp_pos _
    have hnorm : 0 ≤ ricci_hess_norm_sq s := h_ricci_hess_nonneg s
    positivity
  linarith


-- ============================================================================
-- 4. ТОЧНЫЙ НЕЛИНЕЙНЫЙ СВИДЕТЕЛЬ ДЛЯ `SatisfiesPlanckRicciODE` (БЕЗ ЛИНЕАРИЗАЦИИ)
-- ============================================================================

/-- Точный свидетель существования решения НЕЛИНЕЙНОГО ОДУ `SatisfiesPlanckRicciODE 1 u`:
    функция `u(t)` задаётся как обратная к `g(x) = x - 1 + ln(x - 1)` в точке `-2t`,
    что даёт точное тождество `u'(t) = -2 * (1 - 1 / u(t))` и `u(t) > 1` для всех `t ≥ 0`. -/
theorem witness_exact_nonlinear_planck_ode :
    ∃ (l_P : ℝ) (u : ℝ → ℝ),
      0 < l_P ∧
      (∀ t : ℝ, 0 ≤ t → 0 < u t) ∧
      l_P ^ 2 < u 0 ∧
      SatisfiesPlanckRicciODE l_P u ∧
      (∀ t : ℝ, 0 ≤ t → l_P ^ 2 < u t) := by
  let g : ℝ → ℝ := fun x ↦ x - 1 + Real.log (x - 1)
  have hg_deriv : ∀ x : ℝ, 1 < x → HasDerivAt g (x / (x - 1)) x := by
    intro x hx
    have hx1 : x - 1 ≠ 0 := by linarith
    have h1 : HasDerivAt (fun s ↦ s - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h2 : HasDerivAt (fun s ↦ Real.log (s - 1)) (1 / (x - 1)) x :=
      h1.log hx1
    have h_sum := h1.add h2
    have h_eq : 1 + 1 / (x - 1) = x / (x - 1) := by field_simp; ring
    rwa [h_eq] at h_sum
  have hg_strict : StrictMonoOn g (Ioi 1) := by
    intro x hx y hy hxy
    have hx1 : 0 < x - 1 := by simp only [mem_Ioi] at hx; linarith
    have hxy1 : x - 1 < y - 1 := by linarith
    have hlog : Real.log (x - 1) < Real.log (y - 1) := Real.log_lt_log hx1 hxy1
    dsimp [g]
    linarith
  have hg_surj : ∀ y : ℝ, ∃ x ∈ Ioi (1 : ℝ), g x = y := by
    intro y
    let a := 1 + Real.exp (-|y| - 1)
    let b := 2 + |y|
    have ha_gt : 1 < a := by dsimp [a]; linarith [Real.exp_pos (-|y| - 1)]
    have hab : a ≤ b := by
      dsimp [a, b]
      have h_exp_le : Real.exp (-|y| - 1) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [abs_nonneg y])
      linarith [abs_nonneg y]
    have h_cont_ab : ContinuousOn g (Icc a b) := fun x hx ↦
      (hg_deriv x (lt_of_lt_of_le ha_gt hx.1)).continuousAt.continuousWithinAt
    have hga : g a ≤ y := by
      dsimp [g, a]
      have h_sub : 1 + Real.exp (-|y| - 1) - 1 = Real.exp (-|y| - 1) := by ring
      rw [h_sub, Real.log_exp]
      have h_exp_le : Real.exp (-|y| - 1) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [abs_nonneg y])
      linarith [neg_abs_le y]
    have hgb : y ≤ g b := by
      dsimp [g, b]
      have h_sub : 2 + |y| - 1 = 1 + |y| := by ring
      rw [h_sub]
      have h_log_nonneg : 0 ≤ Real.log (1 + |y|) :=
        Real.log_nonneg (by linarith [abs_nonneg y])
      linarith [le_abs_self y]
    obtain ⟨x, hx_mem, hgx⟩ := intermediate_value_Icc hab h_cont_ab ⟨hga, hgb⟩
    exact ⟨x, lt_of_lt_of_le ha_gt hx_mem.1, hgx⟩
  choose g_inv hg_inv_gt hgg_inv using hg_surj
  let u : ℝ → ℝ := fun t ↦ g_inv (-2 * t)
  have hu_gt : ∀ t : ℝ, 1 < u t := fun t ↦ hg_inv_gt (-2 * t)
  have hu_ode : SatisfiesPlanckRicciODE 1 u := by
    intro t _ _
    have hx_gt : 1 < u t := hu_gt t
    have h_lin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    have h_inv_deriv : HasDerivAt g_inv ((u t / (u t - 1))⁻¹) (-2 * t) := by
      refine HasDerivAt.of_local_left_inverse (f := g) ?_ ?_ ?_ ?_
      · rw [Metric.continuousAt_iff]
        intro ε hε
        let y₀ := -2 * t
        let x₀ := g_inv y₀
        have hx₀ : 1 < x₀ := hg_inv_gt y₀
        let δ := min (ε / 2) ((x₀ - 1) / 2)
        have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith)
        have h_left_gt : 1 < x₀ - δ := by
          have : δ ≤ (x₀ - 1) / 2 := min_le_right _ _
          linarith
        have h_right_gt : 1 < x₀ + δ := by linarith
        have hg_left_lt : g (x₀ - δ) < y₀ := by
          rw [← hgg_inv y₀]
          exact hg_strict h_left_gt hx₀ (by linarith)
        have hg_right_gt : y₀ < g (x₀ + δ) := by
          rw [← hgg_inv y₀]
          exact hg_strict hx₀ h_right_gt (by linarith)
        refine ⟨min (y₀ - g (x₀ - δ)) (g (x₀ + δ) - y₀), lt_min (by linarith) (by linarith), ?_⟩
        intro y hy
        rw [Real.dist_eq, abs_lt] at hy
        have hy_lo : g (x₀ - δ) < y := by
          have : -(y₀ - g (x₀ - δ)) < y - y₀ := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hy.1
          linarith
        have hy_hi : y < g (x₀ + δ) := by
          have : y - y₀ < g (x₀ + δ) - y₀ := lt_of_lt_of_le hy.2 (min_le_right _ _)
          linarith
        have h_x_lo : x₀ - δ < g_inv y := by
          by_contra h_le
          push Not at h_le
          have := hg_strict.monotoneOn (hg_inv_gt y) h_left_gt h_le
          rw [hgg_inv y] at this
          linarith
        have h_x_hi : g_inv y < x₀ + δ := by
          by_contra h_ge
          push Not at h_ge
          have := hg_strict.monotoneOn h_right_gt (hg_inv_gt y) h_ge
          rw [hgg_inv y] at this
          linarith
        rw [Real.dist_eq, abs_lt]
        have hδ_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
        constructor <;> linarith
      · dsimp [u]
        exact hg_deriv (g_inv (-2 * t)) hx_gt
      · have : 0 < u t - 1 := by linarith
        positivity
      · exact Filter.Eventually.of_forall hgg_inv
    have h_comp : HasDerivAt u ((u t / (u t - 1))⁻¹ * (-2)) t :=
      HasDerivAt.comp t h_inv_deriv h_lin
    have h_rhs : (u t / (u t - 1))⁻¹ * (-2) = -2 * (1 - 1 ^ 2 / u t) := by
      have : 0 < u t := by linarith
      have : 0 < u t - 1 := by linarith
      field_simp

    rwa [h_rhs] at h_comp
  refine ⟨1, u, zero_lt_one, ?_, ?_, hu_ode, ?_⟩
  · intro t _; have h1 := hu_gt t; linarith
  · norm_num; exact hu_gt 0
  · intro t _; norm_num; exact hu_gt t

end NavierStokesRicciBarrier

#print axioms NavierStokesRicciBarrier.planck_ricci_ode_prevents_collapse
#print axioms NavierStokesRicciBarrier.planck_ricci_curvature_bound_from_ode
#print axioms NavierStokesRicciBarrier.perelman_geometric_F_monotone
#print axioms NavierStokesRicciBarrier.witness_exact_nonlinear_planck_ode
