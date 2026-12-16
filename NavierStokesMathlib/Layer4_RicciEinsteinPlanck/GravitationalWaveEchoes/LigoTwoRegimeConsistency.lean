import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import NavierStokesMathlib.Layer4_RicciEinsteinPlanck.GravitationalWaveEchoes.GravitationalWaveEchoUnitarity
import NavierStokesMathlib.Layer4_RicciEinsteinPlanck.HeatKernelAndWald.StandardModelFirstPrinciples

namespace NavierStokesLigoConsistency

open NavierStokesGWEchoUnitarity NavierStokesStandardModel

-- ============================================================================
-- 1. СОГЛАСОВАНИЕ МИНИМАЛЬНОЙ СТАНДАРТНОЙ МОДЕЛИ (α_SM) И КАНОНИЧЕСКОГО РЕЖИМА (α = 1) С LIGO
-- ============================================================================

theorem standard_model_alpha_consistent_with_ligo_bound
    (R0 R_max gamma_base omega_dimless : ℝ)
    (_hR0_nn : 0 ≤ R0) (_hRmax_pos : 0 < R_max)
    (h_R0_bound : R0 ≤ R_max * Real.exp
      (barvinskyVilkoviskyAlpha standardModelFieldContent * gamma_base * omega_dimless ^ 2)) :
    viscousEchoReflectivity R0 gamma_base
      (barvinskyVilkoviskyAlpha standardModelFieldContent) omega_dimless ≤ R_max := by
  unfold viscousEchoReflectivity
  let x : ℝ := barvinskyVilkoviskyAlpha standardModelFieldContent * gamma_base * omega_dimless ^ 2
  have h_arg : -(barvinskyVilkoviskyAlpha standardModelFieldContent * gamma_base) * omega_dimless ^ 2 = -x := by
    dsimp [x]; ring
  rw [h_arg]
  have h_exp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have h_prod_one : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc R0 * Real.exp (-x)
      ≤ (R_max * Real.exp x) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h_R0_bound h_exp_pos.le
    _ = R_max * (Real.exp x * Real.exp (-x)) := by ring
    _ = R_max * 1 := by rw [h_prod_one]
    _ = R_max := mul_one R_max

theorem canonical_alpha_ge_one_consistent_with_ligo_bound
    (R0 R_max gamma_base alpha omega_dimless : ℝ)
    (_hR0_nn : 0 ≤ R0) (hR0_le1 : R0 ≤ 1)
    (hgamma_nn : 0 ≤ gamma_base) (halpha_ge1 : 1 ≤ alpha)
    (h_damp_bound : Real.exp (-gamma_base * omega_dimless ^ 2) ≤ R_max) :
    viscousEchoReflectivity R0 gamma_base alpha omega_dimless ≤ R_max := by
  unfold viscousEchoReflectivity
  have h_gw_nn : 0 ≤ gamma_base * omega_dimless ^ 2 := by positivity
  have h_exp_le : Real.exp (-(alpha * gamma_base) * omega_dimless ^ 2) ≤
      Real.exp (-gamma_base * omega_dimless ^ 2) := by
    apply Real.exp_le_exp.mpr
    have h_mul : 1 * (gamma_base * omega_dimless ^ 2) ≤ alpha * (gamma_base * omega_dimless ^ 2) :=
      mul_le_mul_of_nonneg_right halpha_ge1 h_gw_nn
    linarith [show -(alpha * gamma_base) * omega_dimless ^ 2 = -(alpha * (gamma_base * omega_dimless ^ 2)) by ring]
  have h_exp_nn : 0 ≤ Real.exp (-(alpha * gamma_base) * omega_dimless ^ 2) := Real.exp_nonneg _
  calc R0 * Real.exp (-(alpha * gamma_base) * omega_dimless ^ 2)
      ≤ 1 * Real.exp (-(alpha * gamma_base) * omega_dimless ^ 2) :=
        mul_le_mul_of_nonneg_right hR0_le1 h_exp_nn
    _ = Real.exp (-(alpha * gamma_base) * omega_dimless ^ 2) := one_mul _
    _ ≤ Real.exp (-gamma_base * omega_dimless ^ 2) := h_exp_le
    _ ≤ R_max := h_damp_bound

-- ============================================================================
-- 2. АНТИВАКУУМНЫЙ СВИДЕТЕЛЬ ДЛЯ ДВУХРЕЖИМНОЙ СОГЛАСОВАННОСТИ С LIGO
-- ============================================================================

theorem witness_ligo_two_regime_consistency :
    viscousEchoReflectivity (1 / 20) 1 (barvinskyVilkoviskyAlpha standardModelFieldContent) 1 ≤ 1 / 10 ∧
    viscousEchoReflectivity 1 4 1 1 ≤ 1 / 10 := by
  refine ⟨?_, ?_⟩
  · apply standard_model_alpha_consistent_with_ligo_bound (1 / 20) (1 / 10) 1 1
      (by norm_num) (by norm_num)
    have h_alpha_pos : 0 < barvinskyVilkoviskyAlpha standardModelFieldContent :=
      standard_model_alpha_explicit.2
    have h_exp_ge1 : 1 ≤ Real.exp (barvinskyVilkoviskyAlpha standardModelFieldContent * 1 * 1 ^ 2) :=
      Real.one_le_exp (by positivity)
    have h_scaled : (1 / 10 : ℝ) * 1 ≤
        (1 / 10 : ℝ) * Real.exp (barvinskyVilkoviskyAlpha standardModelFieldContent * 1 * 1 ^ 2) :=
      mul_le_mul_of_nonneg_left h_exp_ge1 (by norm_num)
    linarith
  · apply canonical_alpha_ge_one_consistent_with_ligo_bound 1 (1 / 10) 4 1 1
      zero_le_one le_rfl (by norm_num) le_rfl
    have h_e_gt2 : (2 : ℝ) < Real.exp 1 := by
      have h1 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have h_e2_gt4 : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    have h_e4_gt10 : (10 : ℝ) < Real.exp 4 := by
      have h_pow : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h_pow]
      have h_sq_eq : (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 := by ring
      rw [h_sq_eq]
      nlinarith
    rw [show (-4 : ℝ) * 1 ^ 2 = -4 by ring, Real.exp_neg]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith

end NavierStokesLigoConsistency
