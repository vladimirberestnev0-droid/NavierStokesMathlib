import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import NavierStokesMathlib.Layer2_SpectralGalerkin.LerayAndPoisson.SpectralPoissonSolver.Solver

open Real Finset

namespace NavierStokesSpectralPoissonWitness

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

lemma laplaceEigenval_pos (L : ℝ) (hL : 0 < L) (k : Mode3) (hk : k ≠ 0) :
    0 < laplaceEigenval L k := by
  unfold laplaceEigenval waveVec
  have h_pref : 0 < 2 * Real.pi / L := div_pos (by positivity) hL
  have h_some : ∃ i : Fin 3, k i ≠ 0 := by
    by_contra h_all; push Not at h_all; exact hk (funext h_all)
  obtain ⟨i, hi⟩ := h_some
  have hi_sq : 0 < ((2 * Real.pi / L) * (k i : ℝ)) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt h_pref) (Int.cast_ne_zero.mpr hi))
  have h0 : 0 ≤ ((2 * Real.pi / L) * (k 0 : ℝ)) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ ((2 * Real.pi / L) * (k 1 : ℝ)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ((2 * Real.pi / L) * (k 2 : ℝ)) ^ 2 := sq_nonneg _
  fin_cases i <;> simp at hi_sq ⊢ <;> linarith

lemma amgm_epstein_step (s d : ℝ) (hs : 0 < s) :
    |d| ≤ (1 / 2 : ℝ) * ((1 + s) ^ 2 * d ^ 2 + 1 / s ^ 2) := by
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs
  have hs2_ne : s ^ 2 ≠ 0 := ne_of_gt hs2_pos
  have hs2_le : s ^ 2 ≤ (1 + s) ^ 2 := pow_le_pow_left₀ (le_of_lt hs) (by linarith) 2
  have h_sq_nonneg : 0 ≤ (s ^ 2 * |d| - 1) ^ 2 := sq_nonneg _
  have h_poly : 2 * (s ^ 2 * |d|) ≤ s ^ 2 * (s ^ 2 * |d| ^ 2) + 1 := by
    linarith [show (s ^ 2 * |d| - 1) ^ 2 = s ^ 2 * (s ^ 2 * |d| ^ 2) + 1 - 2 * (s ^ 2 * |d|) by ring]
  have h_div : 2 * |d| ≤ s ^ 2 * |d| ^ 2 + 1 / s ^ 2 := by
    rw [← mul_le_mul_iff_of_pos_left hs2_pos]
    have h_rhs : s ^ 2 * (s ^ 2 * |d| ^ 2 + 1 / s ^ 2) = s ^ 2 * (s ^ 2 * |d| ^ 2) + 1 := by
      rw [mul_add, mul_one_div_cancel hs2_ne]
    linarith [show s ^ 2 * (2 * |d|) = 2 * (s ^ 2 * |d|) by ring]
  rw [sq_abs] at h_div
  have h_w : s ^ 2 * d ^ 2 ≤ (1 + s) ^ 2 * d ^ 2 :=
    mul_le_mul_of_nonneg_right hs2_le (sq_nonneg d)
  linarith

set_option maxHeartbeats 800000 in
lemma summable_abs_fourierDivCoeff (L : ℝ) (v : Vec3 → Vec3)
    (hv : SpectralH2Divergence L v) :
    Summable (fun k : Mode3 => |fourierDivCoeff L v k|) := by
  have h_ep0 : 0 ≤ NavierStokesEpsteinZeta.epsteinTerm 0 :=
    NavierStokesEpsteinZeta.epsteinTerm_nonneg 0
  let g : Mode3 → ℝ := fun k =>
    (1 / 2 : ℝ) * ((1 + NavierStokesEpsteinZeta.latticeNormSq k) ^ 2 * (fourierDivCoeff L v k) ^ 2) +
    (1 / 2 : ℝ) * ((if k = 0 then (1 : ℝ) else 0) + NavierStokesEpsteinZeta.epsteinTerm k)
  have h_dom : Summable g := by
    dsimp [g]
    refine (hv.h2_summable.mul_left (1 / 2 : ℝ)).add ?_
    refine Summable.mul_left (1 / 2 : ℝ) ?_
    refine Summable.add ?_ NavierStokesEpsteinZeta.summable_epsteinTerm
    exact summable_of_ne_finset_zero (s := {0}) (fun k hk => by simp at hk; simp [hk])
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) h_dom
  dsimp [g]
  by_cases hk : k = 0
  · subst hk
    rw [hv.zero_mean, abs_zero]
    have h_lhs_zero :
        (1 / 2 : ℝ) * ((1 + NavierStokesEpsteinZeta.latticeNormSq 0) ^ 2 * (0 : ℝ) ^ 2) = 0 := by
      ring
    rw [h_lhs_zero, zero_add]
    simp only [↓reduceIte]
    linarith
  · simp only [hk, ↓reduceIte, zero_add]
    unfold NavierStokesEpsteinZeta.epsteinTerm
    rw [if_neg hk]
    have hs_pos : 0 < NavierStokesEpsteinZeta.latticeNormSq k := by
      unfold NavierStokesEpsteinZeta.latticeNormSq
      have h_some : ∃ i : Fin 3, k i ≠ 0 := by
        by_contra h_all; push Not at h_all; exact hk (funext h_all)
      obtain ⟨i, hi⟩ := h_some
      have hi_sq : 0 < (k i : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hi)
      have h0 : 0 ≤ (k 0 : ℝ) ^ 2 := sq_nonneg _
      have h1 : 0 ≤ (k 1 : ℝ) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (k 2 : ℝ) ^ 2 := sq_nonneg _
      fin_cases i <;> simp at hi_sq ⊢ <;> linarith
    have h_amgm := amgm_epstein_step (NavierStokesEpsteinZeta.latticeNormSq k) (fourierDivCoeff L v k) hs_pos
    linarith [show (1 / 2 : ℝ) * ((1 + NavierStokesEpsteinZeta.latticeNormSq k) ^ 2 *
        (fourierDivCoeff L v k) ^ 2 + 1 / (NavierStokesEpsteinZeta.latticeNormSq k) ^ 2) =
      (1 / 2 : ℝ) * ((1 + NavierStokesEpsteinZeta.latticeNormSq k) ^ 2 *
        (fourierDivCoeff L v k) ^ 2) +
      (1 / 2 : ℝ) * (1 / (NavierStokesEpsteinZeta.latticeNormSq k) ^ 2) by ring]

lemma coeff_mul_wave_sq_le_abs_div (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (k : Mode3) (hk : k ≠ 0) (i : Fin 3) :
    |fourierDivCoeff L v k / laplaceEigenval L k| * (waveVec L k i) ^ 2 ≤
      |fourierDivCoeff L v k| := by
  have h_eig_pos : 0 < laplaceEigenval L k := laplaceEigenval_pos L hL k hk
  rw [abs_div, abs_of_pos h_eig_pos]
  have h_w_le : (waveVec L k i) ^ 2 ≤ laplaceEigenval L k := by
    unfold laplaceEigenval
    have h0 : 0 ≤ (waveVec L k 0) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ (waveVec L k 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (waveVec L k 2) ^ 2 := sq_nonneg _
    fin_cases i
    · change (waveVec L k 0) ^ 2 ≤ (waveVec L k 0) ^ 2 + (waveVec L k 1) ^ 2 + (waveVec L k 2) ^ 2; linarith
    · change (waveVec L k 1) ^ 2 ≤ (waveVec L k 0) ^ 2 + (waveVec L k 1) ^ 2 + (waveVec L k 2) ^ 2; linarith
    · change (waveVec L k 2) ^ 2 ≤ (waveVec L k 0) ^ 2 + (waveVec L k 1) ^ 2 + (waveVec L k 2) ^ 2; linarith
  calc (|fourierDivCoeff L v k| / laplaceEigenval L k) * (waveVec L k i) ^ 2
      ≤ (|fourierDivCoeff L v k| / laplaceEigenval L k) * laplaceEigenval L k :=
        mul_le_mul_of_nonneg_left h_w_le (by positivity)
    _ = |fourierDivCoeff L v k| := div_mul_cancel₀ _ (ne_of_gt h_eig_pos)

lemma coeff_mul_wave_le_bound (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (k : Mode3) (hk : k ≠ 0) (i : Fin 3) :
    |fourierDivCoeff L v k / laplaceEigenval L k| * |waveVec L k i| ≤
      (L / (2 * Real.pi)) * |fourierDivCoeff L v k| := by
  have h_pref_pos : 0 < 2 * Real.pi / L := div_pos (by positivity) hL
  have h_L_ne : L ≠ 0 := ne_of_gt hL
  have h_2pi_ne : 2 * Real.pi ≠ 0 := by positivity
  by_cases hki : k i = 0
  · simp [waveVec, hki]; positivity
  · have h_ki_ge1 : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hki
    have h_w_ge : 2 * Real.pi / L ≤ |waveVec L k i| := by
      unfold waveVec
      rw [abs_mul, abs_of_pos h_pref_pos]
      have hm1 := mul_le_mul_of_nonneg_left h_ki_ge1 (le_of_lt h_pref_pos)
      rwa [mul_one] at hm1
    have h_w_le_w2 : |waveVec L k i| ≤ (L / (2 * Real.pi)) * (waveVec L k i) ^ 2 := by
      have h_cancel : (L / (2 * Real.pi)) * (2 * Real.pi / L) = 1 := by
        rw [div_mul_div_cancel₀ h_2pi_ne, div_self h_L_ne]
      have h_sq_abs : (waveVec L k i) ^ 2 = |waveVec L k i| * |waveVec L k i| := by
        rw [← sq, sq_abs]
      rw [h_sq_abs]
      have h_pos2 : 0 < L / (2 * Real.pi) := by positivity
      have hm := mul_le_mul_of_nonneg_left h_w_ge (le_of_lt h_pos2)
      have h_mul := mul_le_mul_of_nonneg_right hm (abs_nonneg (waveVec L k i))
      rw [h_cancel, one_mul, mul_assoc] at h_mul
      exact h_mul
    have h_step := mul_le_mul_of_nonneg_left h_w_le_w2
      (abs_nonneg (fourierDivCoeff L v k / laplaceEigenval L k))
    have h_sq := coeff_mul_wave_sq_le_abs_div L hL v k hk i
    have h_pref2 : 0 ≤ L / (2 * Real.pi) := by positivity
    have h_sq2 := mul_le_mul_of_nonneg_left h_sq h_pref2
    linarith [show |fourierDivCoeff L v k / laplaceEigenval L k| * ((L / (2 * Real.pi)) * (waveVec L k i) ^ 2) =
                   (L / (2 * Real.pi)) * (|fourierDivCoeff L v k / laplaceEigenval L k| * (waveVec L k i) ^ 2) by ring]

end NavierStokesSpectralPoissonWitness
