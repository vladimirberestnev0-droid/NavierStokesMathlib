import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import NavierStokesMathlib.Layer4_RicciEinsteinPlanck.GravitationalWaveEchoes.GravitationalWaveEchoUnitarity

namespace NavierStokesMultiEchoTemplate

open NavierStokesGWEchoUnitarity

noncomputable def nthEchoAmplitude
    (R0 gamma_base alpha omega_dimless : ℝ) (n : ℕ) : ℝ :=
  (viscousEchoReflectivity R0 gamma_base alpha omega_dimless) ^ (n + 1)

noncomputable def multiEchoTrainEnvelope
    (R0 gamma_base alpha omega_dimless : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, nthEchoAmplitude R0 gamma_base alpha omega_dimless n

theorem multi_echo_train_closed_form
    (R0 gamma_base alpha omega_dimless : ℝ) (N : ℕ) :
    (1 - viscousEchoReflectivity R0 gamma_base alpha omega_dimless) *
      multiEchoTrainEnvelope R0 gamma_base alpha omega_dimless N =
    viscousEchoReflectivity R0 gamma_base alpha omega_dimless *
      (1 - (viscousEchoReflectivity R0 gamma_base alpha omega_dimless) ^ N) := by
  unfold multiEchoTrainEnvelope nthEchoAmplitude
  let R : ℝ := viscousEchoReflectivity R0 gamma_base alpha omega_dimless
  have h_geom : (1 - R) * ∑ n ∈ Finset.range N, R ^ n = 1 - R ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have h_factor : ∑ n ∈ Finset.range N, R ^ (n + 1) = R * ∑ n ∈ Finset.range N, R ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  rw [h_factor]
  calc (1 - R) * (R * ∑ n ∈ Finset.range N, R ^ n)
      = R * ((1 - R) * ∑ n ∈ Finset.range N, R ^ n) := by ring
    _ = R * (1 - R ^ N) := by rw [h_geom]

theorem multi_echo_train_uniform_bound
    (R0 gamma_base alpha omega_dimless : ℝ) (N : ℕ)
    (hR_nn : 0 ≤ viscousEchoReflectivity R0 gamma_base alpha omega_dimless)
    (hR_lt1 : viscousEchoReflectivity R0 gamma_base alpha omega_dimless < 1) :
    multiEchoTrainEnvelope R0 gamma_base alpha omega_dimless N ≤
      viscousEchoReflectivity R0 gamma_base alpha omega_dimless /
      (1 - viscousEchoReflectivity R0 gamma_base alpha omega_dimless) := by
  let R : ℝ := viscousEchoReflectivity R0 gamma_base alpha omega_dimless
  have h_1mR_pos : 0 < 1 - R := by linarith
  have h_closed := multi_echo_train_closed_form R0 gamma_base alpha omega_dimless N
  have h_RN_nn : 0 ≤ R ^ N := pow_nonneg hR_nn N
  have h_rhs_le : R * (1 - R ^ N) ≤ R := by
    nlinarith
  have h_mul_le : (1 - R) * multiEchoTrainEnvelope R0 gamma_base alpha omega_dimless N ≤ R := by
    dsimp [R] at h_closed h_rhs_le ⊢
    linarith
  exact (le_div_iff₀' h_1mR_pos).mpr h_mul_le

theorem multi_echo_train_monotone_in_alpha
    (R0 gamma_base alpha1 alpha2 omega_dimless : ℝ) (N : ℕ)
    (hR0_nn : 0 ≤ R0) (hgamma_nn : 0 ≤ gamma_base) (halpha_le : alpha1 ≤ alpha2) :
    multiEchoTrainEnvelope R0 gamma_base alpha2 omega_dimless N ≤
      multiEchoTrainEnvelope R0 gamma_base alpha1 omega_dimless N := by
  unfold multiEchoTrainEnvelope nthEchoAmplitude
  refine Finset.sum_le_sum (fun n _ => ?_)
  have h_R_le : viscousEchoReflectivity R0 gamma_base alpha2 omega_dimless ≤
      viscousEchoReflectivity R0 gamma_base alpha1 omega_dimless := by
    unfold viscousEchoReflectivity
    have h_gw_nn : 0 ≤ gamma_base * omega_dimless ^ 2 := by positivity
    have h_exp : Real.exp (-(alpha2 * gamma_base) * omega_dimless ^ 2) ≤
        Real.exp (-(alpha1 * gamma_base) * omega_dimless ^ 2) := by
      apply Real.exp_le_exp.mpr
      have h_mul : alpha1 * (gamma_base * omega_dimless ^ 2) ≤
          alpha2 * (gamma_base * omega_dimless ^ 2) :=
        mul_le_mul_of_nonneg_right halpha_le h_gw_nn
      linarith [show -(alpha2 * gamma_base) * omega_dimless ^ 2 =
                  -(alpha2 * (gamma_base * omega_dimless ^ 2)) by ring,
                show -(alpha1 * gamma_base) * omega_dimless ^ 2 =
                  -(alpha1 * (gamma_base * omega_dimless ^ 2)) by ring]
    exact mul_le_mul_of_nonneg_left h_exp hR0_nn
  have h_R2_nn : 0 ≤ viscousEchoReflectivity R0 gamma_base alpha2 omega_dimless := by
    unfold viscousEchoReflectivity
    exact mul_nonneg hR0_nn (Real.exp_nonneg _)
  exact pow_le_pow_left₀ h_R2_nn h_R_le (n + 1)

theorem witness_einstein_telescope_multi_echo :
    ∃ (R0 gamma_base alpha omega_dimless : ℝ),
      0 < multiEchoTrainEnvelope R0 gamma_base alpha omega_dimless 3 ∧
      multiEchoTrainEnvelope R0 gamma_base alpha omega_dimless 3 ≤
        viscousEchoReflectivity R0 gamma_base alpha omega_dimless /
        (1 - viscousEchoReflectivity R0 gamma_base alpha omega_dimless) := by
  refine ⟨1, 1, 1, 1, ?_, ?_⟩
  · unfold multiEchoTrainEnvelope nthEchoAmplitude viscousEchoReflectivity
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h_exp_pos : 0 < Real.exp (-(1 * 1) * 1 ^ 2) := Real.exp_pos _
    positivity
  · apply multi_echo_train_uniform_bound 1 1 1 1 3
    · unfold viscousEchoReflectivity; positivity
    · unfold viscousEchoReflectivity
      rw [show -(1 * 1 : ℝ) * 1 ^ 2 = -1 by ring, one_mul, Real.exp_neg]
      have h_e_gt2 : (2 : ℝ) < Real.exp 1 := by
        have h1 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      rw [inv_lt_one_iff₀]
      right
      linarith

end NavierStokesMultiEchoTemplate
