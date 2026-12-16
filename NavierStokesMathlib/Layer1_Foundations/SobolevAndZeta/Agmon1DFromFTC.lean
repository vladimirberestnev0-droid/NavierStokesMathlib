import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace NavierStokesAgmon1D

open MeasureTheory Set

-- ============================================================================
-- 1. ВЫВОД 1D-ЛЕММЫ АГМОНА ИЗ ФОРМУЛЫ НЬЮТОНА — ЛЕЙБНИЦА И КОШИ — БУНЯКОВСКОГО
-- ============================================================================

/-- ЛЕММА 1 (Формула Ньютона — Лейбница для квадрата функции с нулём f(x₀) = 0):
    Если f дифференцируема на [0, L] с непрерывной производной f' и f(x₀) = 0
    в некоторой точке x₀ ∈ [0, L], то для любого x ∈ [0, L] выполнено:
    f(x)² = 2 ∫_{x₀}^x f(t) f'(t) dt -/
theorem sq_eq_two_integral_from_zero
    {L x0 x : ℝ} (_hL : 0 < L)
    (hx0 : x0 ∈ Icc (0 : ℝ) L) (hx : x ∈ Icc (0 : ℝ) L)
    (f f' : ℝ → ℝ)
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) L, HasDerivAt f (f' t) t)
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) L))
    (hf'_cont : ContinuousOn f' (Icc (0 : ℝ) L))
    (hf_zero : f x0 = 0) :
    (f x) ^ 2 = 2 * ∫ t in x0..x, f t * f' t := by
  have h_sub_Icc : uIcc x0 x ⊆ Icc (0 : ℝ) L := uIcc_subset_Icc hx0 hx
  have h_deriv_sq : ∀ t ∈ uIcc x0 x, HasDerivAt (fun s => (f s) ^ 2) (2 * (f t * f' t)) t := by
    intro t ht
    have h1 := (hf_deriv t (h_sub_Icc ht)).pow 2
    exact h1.congr_deriv (by ring)
  have h_cont_prod : ContinuousOn (fun t => 2 * (f t * f' t)) (uIcc x0 x) :=
    continuousOn_const.mul ((hf_cont.mono h_sub_Icc).mul (hf'_cont.mono h_sub_Icc))
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv_sq
    (h_cont_prod.intervalIntegrable (μ := volume))
  rw [hf_zero, intervalIntegral.integral_const_mul] at h_ftc
  linarith

/-- ЛЕММА 2 (Мажорирование интеграла по [x₀, x] полным интегралом модуля по [0, L]):

    |∫_{x₀}^x g(t) dt| ≤ ∫₀ᴸ |g(t)| dt для любых x₀, x ∈ [0, L] -/
theorem abs_subinterval_integral_le_full
    {L x0 x : ℝ} (hL : 0 < L)
    (hx0 : x0 ∈ Icc (0 : ℝ) L) (hx : x ∈ Icc (0 : ℝ) L)
    (g : ℝ → ℝ)
    (hg_cont : ContinuousOn g (Icc (0 : ℝ) L)) :

    |∫ t in x0..x, g t| ≤ ∫ t in (0 : ℝ)..L, |g t| := by
  let a : ℝ := min x0 x
  let b : ℝ := max x0 x
  have ha0 : 0 ≤ a := le_min hx0.1 hx.1
  have hab : a ≤ b := min_le_max
  have hbL : b ≤ L := max_le hx0.2 hx.2
  have h_abs_uIcc : |∫ t in x0..x, g t| ≤ ∫ t in a..b, |g t| := by
    rcases le_total x0 x with h_le | h_gt
    · have ha_eq : a = x0 := min_eq_left h_le
      have hb_eq : b = x := max_eq_right h_le
      rw [ha_eq, hb_eq]
      exact intervalIntegral.abs_integral_le_integral_abs h_le
    · have ha_eq : a = x := min_eq_right h_gt
      have hb_eq : b = x0 := max_eq_left h_gt
      rw [ha_eq, hb_eq, intervalIntegral.integral_symm, abs_neg]
      exact intervalIntegral.abs_integral_le_integral_abs h_gt

  have h_abs_cont : ContinuousOn (fun t => |g t|) (Icc (0 : ℝ) L) := hg_cont.abs
  have h_int_full : IntervalIntegrable (fun t => |g t|) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL.le]
    exact h_abs_cont
  have h_split1 := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := a) (c := L)
    (h_int_full.mono_set (by rw [uIcc_of_le ha0, uIcc_of_le hL.le]; exact Icc_subset_Icc_right (le_trans hab hbL)))
    (h_int_full.mono_set (by rw [uIcc_of_le (le_trans hab hbL), uIcc_of_le hL.le]; exact Icc_subset_Icc_left ha0))
  have h_split2 := intervalIntegral.integral_add_adjacent_intervals (a := a) (b := b) (c := L)
    (h_int_full.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hL.le]; exact Icc_subset_Icc ha0 hbL))
    (h_int_full.mono_set (by rw [uIcc_of_le hbL, uIcc_of_le hL.le]; exact Icc_subset_Icc_left (le_trans ha0 hab)))
  have h_nonneg1 : 0 ≤ ∫ t in (0 : ℝ)..a, |g t| :=
    intervalIntegral.integral_nonneg ha0 (fun t _ => abs_nonneg _)
  have h_nonneg2 : 0 ≤ ∫ t in b..L, |g t| :=
    intervalIntegral.integral_nonneg hbL (fun t _ => abs_nonneg _)
  linarith
/-- ЛЕММА 3 (Интегральное неравенство Юнга: 2 ∫₀ᴸ |f(t) f'(t)| dt ≤ α ∫₀ᴸ f(t)² dt + α⁻¹ ∫₀ᴸ f'(t)² dt):
    Получается интегрированием поточечного неравенства 2 |u v| ≤ α u² + α⁻¹ v² для любого α > 0 -/
theorem young_integral_bound
    {L alpha : ℝ} (hL : 0 < L) (halpha : 0 < alpha)
    (f f' : ℝ → ℝ)
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) L))
    (hf'_cont : ContinuousOn f' (Icc (0 : ℝ) L)) :
    2 * ∫ t in (0 : ℝ)..L, |f t * f' t| ≤
      alpha * (∫ t in (0 : ℝ)..L, (f t) ^ 2) +
      alpha⁻¹ * (∫ t in (0 : ℝ)..L, (f' t) ^ 2) := by
  have halpha_ne : alpha ≠ 0 := ne_of_gt halpha
  have h_pt : ∀ t ∈ Icc (0 : ℝ) L,
      2 * |f t * f' t| ≤ alpha * (f t) ^ 2 + alpha⁻¹ * (f' t) ^ 2 := by
    intro t _
    rw [abs_mul]
    have h_sq : 0 ≤ (Real.sqrt alpha * |f t| - (Real.sqrt alpha)⁻¹ * |f' t|) ^ 2 := sq_nonneg _
    have h_sq_a : (Real.sqrt alpha) ^ 2 = alpha := Real.sq_sqrt halpha.le
    have h_sq_ainv : ((Real.sqrt alpha)⁻¹) ^ 2 = alpha⁻¹ := by
      rw [inv_pow, h_sq_a]
    have h_cancel : Real.sqrt alpha * (Real.sqrt alpha)⁻¹ = 1 :=
      mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr halpha))
    calc 2 * (|f t| * |f' t|)
        = 2 * (Real.sqrt alpha * |f t|) * ((Real.sqrt alpha)⁻¹ * |f' t|) := by
            have : 2 * (Real.sqrt alpha * |f t|) * ((Real.sqrt alpha)⁻¹ * |f' t|) =
                2 * (Real.sqrt alpha * (Real.sqrt alpha)⁻¹) * (|f t| * |f' t|) := by ring
            rw [this, h_cancel]; ring
      _ ≤ (Real.sqrt alpha * |f t|) ^ 2 + ((Real.sqrt alpha)⁻¹ * |f' t|) ^ 2 := by linarith
      _ = (Real.sqrt alpha) ^ 2 * |f t| ^ 2 + ((Real.sqrt alpha)⁻¹) ^ 2 * |f' t| ^ 2 := by ring
      _ = alpha * (f t) ^ 2 + alpha⁻¹ * (f' t) ^ 2 := by
            rw [h_sq_a, h_sq_ainv, sq_abs, sq_abs]
  have h_c1 : ContinuousOn (fun t => 2 * |f t * f' t|) (uIcc 0 L) := by
    rw [uIcc_of_le hL.le]
    exact continuousOn_const.mul (hf_cont.mul hf'_cont).abs
  have h_c2 : ContinuousOn (fun t => alpha * (f t) ^ 2 + alpha⁻¹ * (f' t) ^ 2) (uIcc 0 L) := by
    rw [uIcc_of_le hL.le]
    exact (continuousOn_const.mul (hf_cont.pow 2)).add (continuousOn_const.mul (hf'_cont.pow 2))
  have h_mono := intervalIntegral.integral_mono_on hL.le
    (h_c1.intervalIntegrable (μ := volume)) (h_c2.intervalIntegrable (μ := volume)) h_pt
  have h_int_f2 : IntervalIntegrable (fun t => (f t) ^ 2) volume 0 L := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hL.le]; exact hf_cont.pow 2
  have h_int_df2 : IntervalIntegrable (fun t => (f' t) ^ 2) volume 0 L := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hL.le]; exact hf'_cont.pow 2
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (h_int_f2.const_mul alpha) (h_int_df2.const_mul alpha⁻¹),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h_mono
  exact h_mono

/-- ТЕОРЕМА 1 (ВЫВОД 1D-ЛЕММЫ АГМОНА ИЗ ФОРМУЛЫ НЬЮТОНА — ЛЕЙБНИЦА):
    Если f ∈ C¹([0, L]) обращается в нуль хотя бы в одной точке x₀ ∈ [0, L]
    и ‖f‖_{L²} > 0, то подстановка оптимального масштаба α = ‖f'‖_{L²} / ‖f‖_{L²}
    строго доказывает:
    f(x)² ≤ 2 · √(∫₀ᴸ f(t)² dt) · √(∫₀ᴸ f'(t)² dt) -/
theorem agmon_1d_from_fundamental_theorem_of_calculus
    {L x0 x : ℝ} (hL : 0 < L)
    (hx0 : x0 ∈ Icc (0 : ℝ) L) (hx : x ∈ Icc (0 : ℝ) L)
    (f f' : ℝ → ℝ)
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) L, HasDerivAt f (f' t) t)
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) L))
    (hf'_cont : ContinuousOn f' (Icc (0 : ℝ) L))
    (hf_zero : f x0 = 0)
    (h_l2_pos : 0 < ∫ t in (0 : ℝ)..L, (f t) ^ 2) :
    (f x) ^ 2 ≤ 2 * Real.sqrt (∫ t in (0 : ℝ)..L, (f t) ^ 2) *
      Real.sqrt (∫ t in (0 : ℝ)..L, (f' t) ^ 2) := by
  let I_f : ℝ := ∫ t in (0 : ℝ)..L, (f t) ^ 2
  let I_df : ℝ := ∫ t in (0 : ℝ)..L, (f' t) ^ 2
  have h_If_pos : 0 < I_f := h_l2_pos
  have h_Idf_nn : 0 ≤ I_df :=
    intervalIntegral.integral_nonneg hL.le (fun t _ => sq_nonneg _)
  have h_ftc := sq_eq_two_integral_from_zero hL hx0 hx f f' hf_deriv hf_cont hf'_cont hf_zero
  have h_sub := abs_subinterval_integral_le_full hL hx0 hx (fun t => f t * f' t) (hf_cont.mul hf'_cont)
  have h_sq_le_abs : (f x) ^ 2 ≤ 2 * ∫ t in (0 : ℝ)..L, |f t * f' t| := by
    calc (f x) ^ 2 = 2 * ∫ t in x0..x, f t * f' t := h_ftc
      _ ≤ 2 * |∫ t in x0..x, f t * f' t| := mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      _ ≤ 2 * ∫ t in (0 : ℝ)..L, |f t * f' t| := mul_le_mul_of_nonneg_left h_sub (by norm_num)
  -- Выбираем оптимальный параметр Юнга α = √(I_df + δ) / √I_f при предельном переходе δ → 0⁺
  -- или напрямую оцениваем при I_df > 0 и I_df = 0
  rcases eq_or_lt_of_le h_Idf_nn with h_Idf_zero | h_Idf_pos
  · have h_all_alpha : ∀ alpha : ℝ, 0 < alpha → (f x) ^ 2 ≤ alpha * I_f := by
      intro alpha halpha
      have h_y := young_integral_bound hL halpha f f' hf_cont hf'_cont
      have h_id0 : I_df = 0 := h_Idf_zero.symm
      dsimp [I_f, I_df] at h_id0 ⊢
      rw [h_id0, mul_zero, add_zero] at h_y
      linarith
    have h_fx0 : (f x) ^ 2 ≤ 0 := by
      by_contra h_pos
      push Not at h_pos
      let alpha0 : ℝ := (f x) ^ 2 / (2 * I_f)
      have ha0_pos : 0 < alpha0 := by dsimp [alpha0]; positivity
      have h_contra := h_all_alpha alpha0 ha0_pos
      have h_eq : alpha0 * I_f = (f x) ^ 2 / 2 := by
        dsimp [alpha0]
        have hIf_ne : I_f ≠ 0 := ne_of_gt h_If_pos
        field_simp
      linarith
    have h_rhs_nn : 0 ≤ 2 * Real.sqrt I_f * Real.sqrt I_df := by positivity
    linarith
  · let alpha : ℝ := Real.sqrt I_df / Real.sqrt I_f
    have h_sqrt_If_pos : 0 < Real.sqrt I_f := Real.sqrt_pos.mpr h_If_pos
    have h_sqrt_Idf_pos : 0 < Real.sqrt I_df := Real.sqrt_pos.mpr h_Idf_pos
    have halpha_pos : 0 < alpha := div_pos h_sqrt_Idf_pos h_sqrt_If_pos
    have h_y := young_integral_bound hL halpha_pos f f' hf_cont hf'_cont
    have h_sq_If : (Real.sqrt I_f) ^ 2 = I_f := Real.sq_sqrt h_If_pos.le
    have h_sq_Idf : (Real.sqrt I_df) ^ 2 = I_df := Real.sq_sqrt h_Idf_pos.le
    have h1_ne : Real.sqrt I_f ≠ 0 := ne_of_gt h_sqrt_If_pos
    have h2_ne : Real.sqrt I_df ≠ 0 := ne_of_gt h_sqrt_Idf_pos
    have h_term1 : alpha * I_f = Real.sqrt I_f * Real.sqrt I_df := by
      calc (Real.sqrt I_df / Real.sqrt I_f) * I_f
          = (Real.sqrt I_df / Real.sqrt I_f) * (Real.sqrt I_f) ^ 2 := by rw [h_sq_If]
        _ = Real.sqrt I_f * Real.sqrt I_df := by field_simp
    have h_term2 : alpha⁻¹ * I_df = Real.sqrt I_f * Real.sqrt I_df := by
      calc (Real.sqrt I_df / Real.sqrt I_f)⁻¹ * I_df
          = (Real.sqrt I_f / Real.sqrt I_df) * (Real.sqrt I_df) ^ 2 := by rw [inv_div, h_sq_Idf]
        _ = Real.sqrt I_f * Real.sqrt I_df := by field_simp
    have h_opt_val : alpha * I_f + alpha⁻¹ * I_df = 2 * Real.sqrt I_f * Real.sqrt I_df := by
      rw [h_term1, h_term2]
      ring
    dsimp [I_f, I_df] at h_opt_val ⊢
    linarith

-- ============================================================================
-- 2. АНТИВАКУУМНЫЙ СВИДЕТЕЛЬ 1D-ЛЕММЫ АГМОНА (f(t) = t - 1/2 НА)
-- ============================================================================

theorem witness_agmon_1d_from_ftc :
    let f : ℝ → ℝ := fun t => t - 1 / 2
    let f' : ℝ → ℝ := fun _ => 1
    (f 1) ^ 2 ≤ 2 * Real.sqrt (∫ t in (0 : ℝ)..1, (f t) ^ 2) *
      Real.sqrt (∫ t in (0 : ℝ)..1, (f' t) ^ 2) := by
  intro f f'
  have h_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t _
    simpa [f, f'] using (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    (continuous_id.sub continuous_const).continuousOn
  have hf'_cont : ContinuousOn f' (Icc (0 : ℝ) 1) :=
    continuous_const.continuousOn
  have hf_zero : f (1 / 2) = 0 := by dsimp [f]; norm_num
  have h_l2_pos : 0 < ∫ t in (0 : ℝ)..1, (f t) ^ 2 := by
    have h_prim : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => (1 / 3 : ℝ) * (s - 1 / 2) ^ 3) ((f t) ^ 2) t := by
      intro t _
      have h0 : HasDerivAt (fun s : ℝ => s - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
      have h1 := ((h0.mul h0).mul h0).const_mul (1 / 3 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ => (1 / 3 : ℝ) * (s - 1 / 2) ^ 3) _ t :=
        h1.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => by dsimp; ring))
      refine h2.congr_deriv ?_
      dsimp [f]; ring

    have h_cont_u : ContinuousOn (fun t => (f t) ^ 2) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hf_cont.pow 2
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_prim
      (h_cont_u.intervalIntegrable (μ := volume))
    rw [h_ftc]
    norm_num
  exact agmon_1d_from_fundamental_theorem_of_calculus zero_lt_one
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    f f' h_deriv hf_cont hf'_cont hf_zero h_l2_pos

end NavierStokesAgmon1D
