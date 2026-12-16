import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import NavierStokesMathlib.Layer3_ConformalRegularity.SubcriticalW14.SubcriticalW14Coercivity

open Real MeasureTheory intervalIntegral Set Filter
open NavierStokesSubcriticalW14

namespace NavierStokesNonlinearH2Closure

-- ============================================================================
-- 1. ТОЧНАЯ ОЦЕНКА ПРОИЗВОДНОЙ КОНФОРМНОГО МНОЖИТЕЛЯ ∂_w (φ²(w))
-- ============================================================================

/-- Конформный фактор φ²(w) = 1 + κ w² ln(1 + w² / ω₀²) -/
noncomputable def confFactorW (kappa omega0 w : ℝ) : ℝ :=
  1 + kappa * w ^ 2 * Real.log (1 + w ^ 2 / omega0 ^ 2)

/-- Явная производная конформного фактора по амплитуде завихрённости w:
    ∂_w(φ²(w)) = 2 κ w ln(1 + w² / ω₀²) + 2 κ w³ / (ω₀² + w²) -/
noncomputable def confFactorDerivW (kappa omega0 w : ℝ) : ℝ :=
  2 * kappa * w * Real.log (1 + w ^ 2 / omega0 ^ 2) +
    (2 * kappa * w ^ 3) / (omega0 ^ 2 + w ^ 2)

/-- ТЕОРЕМА 1 (Неотрицательность и логарифмическая верхняя граница производной φ²(w)):
    Для всех κ ≥ 0, ω₀ > 0 и w ≥ 0 производная ∂_w(φ²(w)) удовлетворяет оценке:
    0 ≤ ∂_w(φ²(w)) ≤ 2 κ w (ln(1 + w² / ω₀²) + 1) -/
theorem conformal_factor_derivative_bound (kappa omega0 w : ℝ)
    (hkap : 0 ≤ kappa) (homega0 : 0 < omega0) (hw : 0 ≤ w) :
    0 ≤ confFactorDerivW kappa omega0 w ∧
    confFactorDerivW kappa omega0 w ≤
      2 * kappa * w * (Real.log (1 + w ^ 2 / omega0 ^ 2) + 1) := by
  unfold confFactorDerivW
  have h_om2_pos : 0 < omega0 ^ 2 := sq_pos_of_pos homega0
  have h_denom_pos : 0 < omega0 ^ 2 + w ^ 2 := by positivity
  have h_log_nn : 0 ≤ Real.log (1 + w ^ 2 / omega0 ^ 2) := by
    have h_ratio_nn : 0 ≤ w ^ 2 / omega0 ^ 2 := by positivity
    exact Real.log_nonneg (by linarith)

  have h_two : (0 : ℝ) < 2 := by norm_num
  have h_term1_nn : 0 ≤ 2 * kappa * w * Real.log (1 + w ^ 2 / omega0 ^ 2) := by positivity
  have h_term2_nn : 0 ≤ (2 * kappa * w ^ 3) / (omega0 ^ 2 + w ^ 2) := by positivity
  have h_w2_le_denom : w ^ 2 ≤ omega0 ^ 2 + w ^ 2 := by linarith
  have h_frac_le : (2 * kappa * w ^ 3) / (omega0 ^ 2 + w ^ 2) ≤ 2 * kappa * w := by
    rw [div_le_iff₀ h_denom_pos]
    have h_num_eq : 2 * kappa * w ^ 3 = (2 * kappa * w) * w ^ 2 := by ring
    rw [h_num_eq]
    have h_pref_nn : 0 ≤ 2 * kappa * w := by positivity
    exact mul_le_mul_of_nonneg_left h_w2_le_denom h_pref_nn
  refine ⟨by linarith, ?_⟩
  have h_expand : 2 * kappa * w * (Real.log (1 + w ^ 2 / omega0 ^ 2) + 1) =
      2 * kappa * w * Real.log (1 + w ^ 2 / omega0 ^ 2) + 2 * kappa * w := by ring
  linarith

-- ============================================================================
-- 2. ПОГЛОЩЕНИЕ КРОСС-ГРАДИЕНТА ∇(φ²) ПОЛОВИНОЙ ГЛАВНОЙ H²-ДИССИПАЦИИ
-- ============================================================================

/-- ТЕОРЕМА 2 (Поглощение кросс-градиента конформного множителя по неравенству Юнга):
    При тестировании H²-уравнения с -Δω нелинейный кросс-градиентный член I_cross,
    удовлетворяющий оценке |I_cross| ≤ C_cr · √(ν φ² H₂) · √(W₁₄), поглощается
    половиной главной конформно-вязкой диссипации (1/2) ν φ² H₂, оставляя
    строго положительный диссипативный резерв (1/2) ν φ² H₂ и W^{1,4}-остаток:
    I_cross - ν φ² H₂ ≤ - (1 / 2) ν φ² H₂ + (1 / 2) C_cr² · W₁₄ -/
theorem pointwise_cross_gradient_young_absorption
    (nu phi_sq H2 W14 C_cr I_cross : ℝ)
    (hnu : 0 < nu) (hphi : 1 ≤ phi_sq) (hH2 : 0 ≤ H2) (hW14 : 0 ≤ W14)
    (h_cross_bound : |I_cross| ≤ C_cr * Real.sqrt (nu * phi_sq * H2) * Real.sqrt W14) :
    I_cross - nu * phi_sq * H2 ≤
      - (1 / 2 : ℝ) * (nu * phi_sq * H2) + (1 / 2 : ℝ) * C_cr ^ 2 * W14 := by
  have h_phi_pos : 0 < phi_sq := by linarith
  have h_diss_nn : 0 ≤ nu * phi_sq * H2 := by positivity
  have h_sq_nonneg : 0 ≤ (Real.sqrt (nu * phi_sq * H2) - C_cr * Real.sqrt W14) ^ 2 := sq_nonneg _
  have h_sqrt_diss : Real.sqrt (nu * phi_sq * H2) ^ 2 = nu * phi_sq * H2 := Real.sq_sqrt h_diss_nn
  have h_sqrt_w14 : Real.sqrt W14 ^ 2 = W14 := Real.sq_sqrt hW14
  have h_amgm :
      2 * (C_cr * Real.sqrt (nu * phi_sq * H2) * Real.sqrt W14) ≤
      nu * phi_sq * H2 + C_cr ^ 2 * W14 := by
    have h_exp :
        (Real.sqrt (nu * phi_sq * H2) - C_cr * Real.sqrt W14) ^ 2 =
        Real.sqrt (nu * phi_sq * H2) ^ 2 -
          2 * (C_cr * Real.sqrt (nu * phi_sq * H2) * Real.sqrt W14) +
          C_cr ^ 2 * Real.sqrt W14 ^ 2 := by ring
    rw [h_exp, h_sqrt_diss, h_sqrt_w14] at h_sq_nonneg
    linarith
  have h_abs_le : I_cross ≤ |I_cross| := le_abs_self I_cross
  linarith

-- ============================================================================
-- 3. ЗАМКНУТЫЙ АПРИОРНЫЙ H²-БЮДЖЕТ ЧЕРЕЗ W^{1,4}-КОНТРОЛЬ (БЕЗ ПОРОГА C_BS ≤ νκ)
-- ============================================================================

/-- ТЕОРЕМА 3 (Безусловное интегральное замыкание H²-палинстрофии через W^{1,4}-бюджет):
    Если эволюция палинстрофии D(t) ≥ 0 удовлетворяет дифференциальному неравенству
      D'(s) + (1 / 2) ν H₂(s) ≤ (1 / 2) C_cr² W₁₄(s)
    на отрезке [0, T], где интегральный W^{1,4}-бюджет ограничен (∫₀ᵀ W₁₄(s) ds ≤ B_W14),
    то интегральная H²-норма строго ограничена при ЛЮБОМ κ > 0:
      ∫₀ᵀ H₂(s) ds ≤ (2 / ν) D(0) + (C_cr² / ν) B_W14 -/
theorem nonlinear_h2_palinstrophy_closure
    (nu C_cr T B_W14 : ℝ)
    (D D' H2 W14 : ℝ → ℝ)
    (hnu : 0 < nu) (hT : 0 ≤ T)
    (hD_T_nonneg : 0 ≤ D T)
    (h_deriv_D : ∀ s ∈ uIcc 0 T, HasDerivAt D (D' s) s)
    (h_int_D' : IntervalIntegrable D' volume 0 T)
    (h_int_H2 : IntervalIntegrable H2 volume 0 T)
    (h_int_W14 : IntervalIntegrable W14 volume 0 T)
    (h_diff_ineq : ∀ s ∈ Icc 0 T,
      D' s + (1 / 2 : ℝ) * nu * H2 s ≤ (1 / 2 : ℝ) * C_cr ^ 2 * W14 s)
    (h_w14_budget : (∫ s in (0 : ℝ)..T, W14 s) ≤ B_W14) :
    (∫ s in (0 : ℝ)..T, H2 s) ≤ (2 / nu) * D 0 + (C_cr ^ 2 / nu) * B_W14 := by
  have h_ftc : (∫ s in (0 : ℝ)..T, D' s) = D T - D 0 :=
    integral_eq_sub_of_hasDerivAt h_deriv_D h_int_D'
  have h_lhs_int : IntervalIntegrable (fun s => D' s + (1 / 2 : ℝ) * nu * H2 s) volume 0 T :=
    h_int_D'.add (h_int_H2.const_mul _)
  have h_rhs_int : IntervalIntegrable (fun s => (1 / 2 : ℝ) * C_cr ^ 2 * W14 s) volume 0 T :=
    h_int_W14.const_mul _
  have h_int_ineq := intervalIntegral.integral_mono_on hT h_lhs_int h_rhs_int h_diff_ineq
  rw [intervalIntegral.integral_add h_int_D' (h_int_H2.const_mul _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      h_ftc] at h_int_ineq
  have h_c2_nn : 0 ≤ (1 / 2 : ℝ) * C_cr ^ 2 := by positivity
  have h_rhs_bound :
      (1 / 2 : ℝ) * C_cr ^ 2 * (∫ s in (0 : ℝ)..T, W14 s) ≤ (1 / 2 : ℝ) * C_cr ^ 2 * B_W14 :=
    mul_le_mul_of_nonneg_left h_w14_budget h_c2_nn
  have h_half_nu_int :
      (1 / 2 : ℝ) * nu * (∫ s in (0 : ℝ)..T, H2 s) ≤ D 0 + (1 / 2 : ℝ) * C_cr ^ 2 * B_W14 := by
    linarith
  have h_nu_ne : nu ≠ 0 := ne_of_gt hnu
  calc (∫ s in (0 : ℝ)..T, H2 s)
    _ = (2 / nu) * ((1 / 2 : ℝ) * nu * (∫ s in (0 : ℝ)..T, H2 s)) := by
        field_simp
    _ ≤ (2 / nu) * (D 0 + (1 / 2 : ℝ) * C_cr ^ 2 * B_W14) :=
        mul_le_mul_of_nonneg_left h_half_nu_int (by positivity)
    _ = (2 / nu) * D 0 + (C_cr ^ 2 / nu) * B_W14 := by
        field_simp;

end NavierStokesNonlinearH2Closure

#print axioms NavierStokesNonlinearH2Closure.conformal_factor_derivative_bound
#print axioms NavierStokesNonlinearH2Closure.pointwise_cross_gradient_young_absorption
#print axioms NavierStokesNonlinearH2Closure.nonlinear_h2_palinstrophy_closure
