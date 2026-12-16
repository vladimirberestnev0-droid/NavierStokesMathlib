import Mathlib.Analysis.Calculus.ContDiff.Basic
import NavierStokesMathlib.Layer2_SpectralGalerkin.LerayAndPoisson.SpectralPoissonSolver.Deriv

open Real Finset ContinuousLinearMap

namespace NavierStokesSpectralPoissonWitness

set_option maxHeartbeats 1600000

lemma phaseAngle_shift (L : ℝ) (k : Mode3) (i : Fin 3) (x : Vec3) (t : ℝ) :
    phaseAngle L k (x + t • basisVec i) = phaseAngle L k x + waveVec L k i * t := by
  unfold phaseAngle basisVec
  fin_cases i <;> simp <;> ring

lemma partialDeriv_eq_deriv_line (F : Vec3 → ℝ) (i : Fin 3) (x : Vec3) (d : ℝ)
    (h_dir : HasDerivAt (fun t : ℝ => F (x + t • basisVec i)) d 0)
    (h_diff : DifferentiableAt ℝ F x) :
    partialDeriv i F x = d := by
  unfold partialDeriv
  have h_line : HasDerivAt (fun t : ℝ => x + t • basisVec i) (basisVec i) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec i)).const_add x
  have h_f0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • basisVec i) := by
    simpa only [zero_smul, add_zero] using h_diff.hasFDerivAt
  have h_comp := h_f0.comp_hasDerivAt (0 : ℝ) h_line
  exact h_comp.unique h_dir

lemma dir_deriv_spectralPoissonSolver (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (hv : SpectralH2Divergence L v) (i : Fin 3) (x : Vec3) :
    HasDerivAt (fun t : ℝ => spectralPoissonSolver L v (x + t • basisVec i))
      (∑' k : Mode3,
        (if k = 0 then 0 else -(fourierDivCoeff L v k / laplaceEigenval L k)) *
          (-waveVec L k i * Real.sin (phaseAngle L k x))) 0 := by
  have h_abs_sum := summable_abs_fourierDivCoeff L v hv
  let c : Mode3 → ℝ := fun k =>
    if k = 0 then 0 else -(fourierDivCoeff L v k / laplaceEigenval L k)
  have hx0 : x + (0 : ℝ) • basisVec i = x := by simp
  unfold spectralPoissonSolver
  have h_main := hasDerivAt_tsum_real
    (f := fun k t => c k * fourierCosMode L k (x + t • basisVec i))
    (f' := fun k t => c k * (-waveVec L k i * Real.sin (phaseAngle L k (x + t • basisVec i))))
    (u := fun k => (L / (2 * Real.pi)) * |fourierDivCoeff L v k|)
    (t₀ := 0) (h_abs_sum.mul_left _) (fun k t => ?_) (fun k t => ?_) (fun t => ?_)
  · simpa only [c, ite_mul, zero_mul, hx0] using h_main
  · by_cases hk : k = 0
    · simp only [c, hk, ↓reduceIte, zero_mul]
      exact hasDerivAt_const (x := t) (c := (0 : ℝ))
    · have h1 : HasDerivAt (fun s => phaseAngle L k x + waveVec L k i * s) (waveVec L k i) t := by
        simpa using ((hasDerivAt_id t).const_mul (waveVec L k i)).const_add (phaseAngle L k x)
      have h2 := ((Real.hasDerivAt_cos _).comp t h1).const_mul (c k)
      have h_fn : (fun y => c k * (Real.cos ∘ fun s => phaseAngle L k x + waveVec L k i * s) y) =
          (fun s => c k * fourierCosMode L k (x + s • basisVec i)) := by
        ext s; unfold fourierCosMode; rw [phaseAngle_shift]; rfl
      have h_der : c k * (-Real.sin (phaseAngle L k x + waveVec L k i * t) * waveVec L k i) =
          c k * (-waveVec L k i * Real.sin (phaseAngle L k (x + t • basisVec i))) := by
        rw [phaseAngle_shift]; ring
      rwa [h_fn, h_der] at h2
  · by_cases hk : k = 0
    · simp [c, hk]; positivity
    · dsimp [c]; rw [if_neg hk, abs_mul, abs_mul, abs_neg, abs_neg]
      have h_sin : |Real.sin (phaseAngle L k (x + t • basisVec i))| ≤ 1 := Real.abs_sin_le_one _
      have h_b := coeff_mul_wave_le_bound L hL v k hk i
      have h_nn : 0 ≤ |fourierDivCoeff L v k / laplaceEigenval L k| := abs_nonneg _
      have h_step : |fourierDivCoeff L v k / laplaceEigenval L k| *
          (|waveVec L k i| * |Real.sin (phaseAngle L k (x + t • basisVec i))|) ≤

          |fourierDivCoeff L v k / laplaceEigenval L k| * |waveVec L k i| :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) h_sin) h_nn
      linarith
  · refine Summable.of_norm_bounded (g := fun k => (L / (2 * Real.pi)) ^ 2 * |fourierDivCoeff L v k|)
      (h_abs_sum.mul_left _) (fun k => ?_)
    by_cases hk : k = 0
    · simp [c, hk]; positivity
    · dsimp [c]; rw [if_neg hk, abs_mul, abs_neg]
      have h_cos : |fourierCosMode L k (x + t • basisVec i)| ≤ 1 := Real.abs_cos_le_one _
      have h_eig_pos := laplaceEigenval_pos L hL k hk
      have h_some : ∃ j : Fin 3, k j ≠ 0 := by
        by_contra h_all; push Not at h_all; exact hk (funext h_all)
      obtain ⟨j, hj⟩ := h_some
      have h_kj : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
      have h_pref : 0 < 2 * Real.pi / L := div_pos (by positivity) hL
      have h_eig_ge : (2 * Real.pi / L) ^ 2 ≤ laplaceEigenval L k := by
        unfold laplaceEigenval waveVec
        have h_sq1 : (2 * Real.pi / L) ^ 2 ≤ ((2 * Real.pi / L) * (k j : ℝ)) ^ 2 := by
          have : 1 ≤ (k j : ℝ) ^ 2 := by nlinarith [sq_abs (k j : ℝ)]
          nlinarith [sq_nonneg (2 * Real.pi / L)]
        have h0 : 0 ≤ ((2 * Real.pi / L) * (k 0 : ℝ)) ^ 2 := sq_nonneg _
        have h1 : 0 ≤ ((2 * Real.pi / L) * (k 1 : ℝ)) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ ((2 * Real.pi / L) * (k 2 : ℝ)) ^ 2 := sq_nonneg _
        fin_cases j <;> dsimp at h_sq1 <;> linarith
      have h_c_le : |fourierDivCoeff L v k / laplaceEigenval L k| ≤
          (L / (2 * Real.pi)) ^ 2 * |fourierDivCoeff L v k| := by
        rw [abs_div, abs_of_pos h_eig_pos, div_le_iff₀ h_eig_pos]
        have h_L_ne : L ≠ 0 := ne_of_gt hL
        have h_2pi_ne : 2 * Real.pi ≠ 0 := by positivity
        have h_cancel : (L / (2 * Real.pi)) ^ 2 * (2 * Real.pi / L) ^ 2 = 1 := by
          rw [← mul_pow, div_mul_div_cancel₀ h_2pi_ne, div_self h_L_ne, one_pow]
        have hm1 := mul_le_mul_of_nonneg_left h_eig_ge
          (show 0 ≤ (L / (2 * Real.pi)) ^ 2 * |fourierDivCoeff L v k| by positivity)
        have h_alg : (L / (2 * Real.pi)) ^ 2 * |fourierDivCoeff L v k| * (2 * Real.pi / L) ^ 2 =

            |fourierDivCoeff L v k| := by
          calc (L / (2 * Real.pi)) ^ 2 * |fourierDivCoeff L v k| * (2 * Real.pi / L) ^ 2
              = ((L / (2 * Real.pi)) ^ 2 * (2 * Real.pi / L) ^ 2) * |fourierDivCoeff L v k| := by ring
            _ = |fourierDivCoeff L v k| := by rw [h_cancel, one_mul]
        linarith
      nlinarith [abs_nonneg (fourierDivCoeff L v k / laplaceEigenval L k)]


lemma continuous_first_partial_series (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (hv : SpectralH2Divergence L v) (i : Fin 3) :
    Continuous (fun x : Vec3 => ∑' k : Mode3,
      (if k = 0 then 0 else -(fourierDivCoeff L v k / laplaceEigenval L k)) *
        (-waveVec L k i * Real.sin (phaseAngle L k x))) := by
  have h_abs_sum := summable_abs_fourierDivCoeff L v hv
  refine continuous_tsum (u := fun k => (L / (2 * Real.pi)) * |fourierDivCoeff L v k|)
    (fun k => ?_) (h_abs_sum.mul_left _) (fun k x => ?_)
  · unfold phaseAngle
    fun_prop
  · by_cases hk : k = 0
    · simp [hk]; positivity
    · rw [if_neg hk, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_neg]
      have h_sin : |Real.sin (phaseAngle L k x)| ≤ 1 := Real.abs_sin_le_one _
      have h_b := coeff_mul_wave_le_bound L hL v k hk i
      have h_nn : 0 ≤ |fourierDivCoeff L v k / laplaceEigenval L k| := abs_nonneg _
      have h_step : |fourierDivCoeff L v k / laplaceEigenval L k| *
          (|waveVec L k i| * |Real.sin (phaseAngle L k x)|) ≤

          |fourierDivCoeff L v k / laplaceEigenval L k| * |waveVec L k i| :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) h_sin) h_nn
      linarith

lemma contDiff_one_spectralPoissonSolver (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (hv : SpectralH2Divergence L v) :
    ContDiff ℝ 1 (spectralPoissonSolver L v) :=
  contDiff_one_of_continuous_partials
    (spectralPoissonSolver L v)
    (fun i x => ∑' k : Mode3,
      (if k = 0 then 0 else -(fourierDivCoeff L v k / laplaceEigenval L k)) *
        (-waveVec L k i * Real.sin (phaseAngle L k x)))
    (dir_deriv_spectralPoissonSolver L hL v hv)
    (continuous_first_partial_series L hL v hv)

lemma partialDeriv_spectralPoissonSolver (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (hv : SpectralH2Divergence L v) (i : Fin 3) (x : Vec3) :
    partialDeriv i (spectralPoissonSolver L v) x =
      ∑' k : Mode3,
        (if k = 0 then 0 else -(fourierDivCoeff L v k / laplaceEigenval L k)) *
          (-waveVec L k i * Real.sin (phaseAngle L k x)) :=
  partialDeriv_eq_deriv_line (spectralPoissonSolver L v) i x _
    (dir_deriv_spectralPoissonSolver L hL v hv i x)
    ((contDiff_one_spectralPoissonSolver L hL v hv).differentiable one_ne_zero x)
lemma dir_deriv_first_partial (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (hv : SpectralH2Divergence L v) (i j : Fin 3) (x : Vec3) :
    HasDerivAt (fun t : ℝ => partialDeriv i (spectralPoissonSolver L v) (x + t • basisVec j))
      (∑' k : Mode3,
        (if k = 0 then 0 else -(fourierDivCoeff L v k / laplaceEigenval L k)) *
          (-waveVec L k i * (waveVec L k j * Real.cos (phaseAngle L k x)))) 0 := by
  have h_eq : (fun t : ℝ => partialDeriv i (spectralPoissonSolver L v) (x + t • basisVec j)) =
      (fun t : ℝ => ∑' k : Mode3,
        (if k = 0 then 0 else -(fourierDivCoeff L v k / laplaceEigenval L k)) *
          (-waveVec L k i * Real.sin (phaseAngle L k (x + t • basisVec j)))) := by
    ext t; exact partialDeriv_spectralPoissonSolver L hL v hv i (x + t • basisVec j)
  rw [h_eq]
  have h_abs_sum := summable_abs_fourierDivCoeff L v hv
  let c : Mode3 → ℝ := fun k =>
    if k = 0 then 0 else -(fourierDivCoeff L v k / laplaceEigenval L k)
  have hx0 : x + (0 : ℝ) • basisVec j = x := by simp
  have h_main := hasDerivAt_tsum_real
    (f := fun k t => c k * (-waveVec L k i * Real.sin (phaseAngle L k (x + t • basisVec j))))
    (f' := fun k t => c k * (-waveVec L k i * (waveVec L k j * Real.cos (phaseAngle L k (x + t • basisVec j)))))
    (u := fun k => |fourierDivCoeff L v k|)
    (t₀ := 0) h_abs_sum (fun k t => ?_) (fun k t => ?_) (fun t => ?_)
  · simpa only [c, ite_mul, zero_mul, hx0] using h_main
  · by_cases hk : k = 0
    · simp only [c, hk, ↓reduceIte, zero_mul]
      exact hasDerivAt_const (x := t) (c := (0 : ℝ))
    · have h1 : HasDerivAt (fun s => phaseAngle L k x + waveVec L k j * s) (waveVec L k j) t := by
        simpa using ((hasDerivAt_id t).const_mul (waveVec L k j)).const_add (phaseAngle L k x)
      have h2 := (((Real.hasDerivAt_sin _).comp t h1).const_mul (-waveVec L k i)).const_mul (c k)
      have h_fn : (fun y => c k * (-waveVec L k i * (Real.sin ∘ fun s => phaseAngle L k x + waveVec L k j * s) y)) =
          (fun s => c k * (-waveVec L k i * Real.sin (phaseAngle L k (x + s • basisVec j)))) := by
        ext s; rw [phaseAngle_shift]; rfl
      have h_der : c k * (-waveVec L k i * (Real.cos (phaseAngle L k x + waveVec L k j * t) * waveVec L k j)) =
          c k * (-waveVec L k i * (waveVec L k j * Real.cos (phaseAngle L k (x + t • basisVec j)))) := by
        rw [phaseAngle_shift]; ring
      rwa [h_fn, h_der] at h2
  · by_cases hk : k = 0
    · simp [c, hk]
    · dsimp [c]; rw [if_neg hk, abs_mul, abs_mul, abs_mul, abs_neg, abs_neg]
      have h_cos : |Real.cos (phaseAngle L k (x + t • basisVec j))| ≤ 1 := Real.abs_cos_le_one _
      have h_amgm : |waveVec L k i| * |waveVec L k j| ≤
          (1 / 2 : ℝ) * ((waveVec L k i) ^ 2 + (waveVec L k j) ^ 2) := by
        have h_sq : 0 ≤ (|waveVec L k i| - |waveVec L k j|) ^ 2 := sq_nonneg _
        linarith [sq_abs (waveVec L k i), sq_abs (waveVec L k j),
          show (|waveVec L k i| - |waveVec L k j|) ^ 2 =

            |waveVec L k i| ^ 2 + |waveVec L k j| ^ 2 - 2 * (|waveVec L k i| * |waveVec L k j|) by ring]
      have h_bi := coeff_mul_wave_sq_le_abs_div L hL v k hk i
      have h_bj := coeff_mul_wave_sq_le_abs_div L hL v k hk j
      have h_c_nn : 0 ≤ |fourierDivCoeff L v k / laplaceEigenval L k| := abs_nonneg _
      have h_prod : |fourierDivCoeff L v k / laplaceEigenval L k| * (|waveVec L k i| * |waveVec L k j|) ≤

          |fourierDivCoeff L v k| := by
        calc |fourierDivCoeff L v k / laplaceEigenval L k| * (|waveVec L k i| * |waveVec L k j|)
            ≤ |fourierDivCoeff L v k / laplaceEigenval L k| *
                ((1 / 2 : ℝ) * ((waveVec L k i) ^ 2 + (waveVec L k j) ^ 2)) :=
              mul_le_mul_of_nonneg_left h_amgm h_c_nn
          _ = (1 / 2 : ℝ) * (|fourierDivCoeff L v k / laplaceEigenval L k| * (waveVec L k i) ^ 2) +
              (1 / 2 : ℝ) * (|fourierDivCoeff L v k / laplaceEigenval L k| * (waveVec L k j) ^ 2) := by ring
          _ ≤ (1 / 2 : ℝ) * |fourierDivCoeff L v k| + (1 / 2 : ℝ) * |fourierDivCoeff L v k| := by linarith
          _ = |fourierDivCoeff L v k| := by ring
      nlinarith [mul_nonneg h_c_nn (mul_nonneg (abs_nonneg (waveVec L k i)) (abs_nonneg (waveVec L k j)))]
  · refine Summable.of_norm_bounded (g := fun k => (L / (2 * Real.pi)) * |fourierDivCoeff L v k|)
      (h_abs_sum.mul_left _) (fun k => ?_)
    by_cases hk : k = 0
    · simp [c, hk]; positivity
    · dsimp [c]; rw [if_neg hk, abs_mul, abs_mul, abs_neg, abs_neg]
      have h_sin : |Real.sin (phaseAngle L k (x + t • basisVec j))| ≤ 1 := Real.abs_sin_le_one _
      have h_b := coeff_mul_wave_le_bound L hL v k hk i
      have h_nn : 0 ≤ |fourierDivCoeff L v k / laplaceEigenval L k| := abs_nonneg _
      have h_step : |fourierDivCoeff L v k / laplaceEigenval L k| *
          (|waveVec L k i| * |Real.sin (phaseAngle L k (x + t • basisVec j))|) ≤

          |fourierDivCoeff L v k / laplaceEigenval L k| * |waveVec L k i| :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) h_sin) h_nn
      linarith

lemma continuous_second_partial_series (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (hv : SpectralH2Divergence L v) (i j : Fin 3) :
    Continuous (fun x : Vec3 => ∑' k : Mode3,
      (if k = 0 then 0 else -(fourierDivCoeff L v k / laplaceEigenval L k)) *
        (-waveVec L k i * (waveVec L k j * Real.cos (phaseAngle L k x)))) := by
  have h_abs_sum := summable_abs_fourierDivCoeff L v hv
  refine continuous_tsum (u := fun k => |fourierDivCoeff L v k|)
    (fun k => ?_) h_abs_sum (fun k x => ?_)
  · unfold phaseAngle
    fun_prop
  · by_cases hk : k = 0
    · simp [hk]
    · rw [if_neg hk, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_neg]
      have h_cos : |Real.cos (phaseAngle L k x)| ≤ 1 := Real.abs_cos_le_one _
      have h_amgm : |waveVec L k i| * |waveVec L k j| ≤
          (1 / 2 : ℝ) * ((waveVec L k i) ^ 2 + (waveVec L k j) ^ 2) := by
        have h_sq : 0 ≤ (|waveVec L k i| - |waveVec L k j|) ^ 2 := sq_nonneg _
        linarith [sq_abs (waveVec L k i), sq_abs (waveVec L k j),
          show (|waveVec L k i| - |waveVec L k j|) ^ 2 =

            |waveVec L k i| ^ 2 + |waveVec L k j| ^ 2 - 2 * (|waveVec L k i| * |waveVec L k j|) by ring]
      have h_bi := coeff_mul_wave_sq_le_abs_div L hL v k hk i
      have h_bj := coeff_mul_wave_sq_le_abs_div L hL v k hk j
      have h_c_nn : 0 ≤ |fourierDivCoeff L v k / laplaceEigenval L k| := abs_nonneg _
      have h_prod : |fourierDivCoeff L v k / laplaceEigenval L k| * (|waveVec L k i| * |waveVec L k j|) ≤

          |fourierDivCoeff L v k| := by
        calc |fourierDivCoeff L v k / laplaceEigenval L k| * (|waveVec L k i| * |waveVec L k j|)
            ≤ |fourierDivCoeff L v k / laplaceEigenval L k| *
                ((1 / 2 : ℝ) * ((waveVec L k i) ^ 2 + (waveVec L k j) ^ 2)) :=
              mul_le_mul_of_nonneg_left h_amgm h_c_nn
          _ = (1 / 2 : ℝ) * (|fourierDivCoeff L v k / laplaceEigenval L k| * (waveVec L k i) ^ 2) +
              (1 / 2 : ℝ) * (|fourierDivCoeff L v k / laplaceEigenval L k| * (waveVec L k j) ^ 2) := by ring
          _ ≤ (1 / 2 : ℝ) * |fourierDivCoeff L v k| + (1 / 2 : ℝ) * |fourierDivCoeff L v k| := by linarith
          _ = |fourierDivCoeff L v k| := by ring
      nlinarith [mul_nonneg h_c_nn (mul_nonneg (abs_nonneg (waveVec L k i)) (abs_nonneg (waveVec L k j)))]

theorem spectralPoissonSolver_smooth (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (hv : SpectralH2Divergence L v) :
    ContDiff ℝ 2 (spectralPoissonSolver L v) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun x => (contDiff_one_spectralPoissonSolver L hL v hv).differentiable one_ne_zero x, ?_⟩
  have h_part1 : ∀ i : Fin 3, ContDiff ℝ 1 (partialDeriv i (spectralPoissonSolver L v)) := fun i =>
    contDiff_one_of_continuous_partials
      (partialDeriv i (spectralPoissonSolver L v))
      (fun j x => ∑' k : Mode3,
        (if k = 0 then 0 else -(fourierDivCoeff L v k / laplaceEigenval L k)) *
          (-waveVec L k i * (waveVec L k j * Real.cos (phaseAngle L k x))))
      (dir_deriv_first_partial L hL v hv i)
      (continuous_second_partial_series L hL v hv i)
  have h_fderiv_eq : fderiv ℝ (spectralPoissonSolver L v) =
      fun x =>
        (partialDeriv 0 (spectralPoissonSolver L v) x) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) +
        (partialDeriv 1 (spectralPoissonSolver L v) x) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) +
        (partialDeriv 2 (spectralPoissonSolver L v) x) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) := by
    ext x w
    have h_w : w = w 0 • basisVec 0 + w 1 • basisVec 1 + w 2 • basisVec 2 := by
      ext j; fin_cases j <;> simp [basisVec]
    conv_lhs => rw [h_w]
    simp only [map_add, map_smul, smul_eq_mul, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      partialDeriv]
    ring
  rw [h_fderiv_eq]
  have hc0 : ContDiff ℝ 1 (fun _ : Vec3 =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)) := contDiff_const
  have hc1 : ContDiff ℝ 1 (fun _ : Vec3 =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)) := contDiff_const
  have hc2 : ContDiff ℝ 1 (fun _ : Vec3 =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)) := contDiff_const
  refine ⟨fun h => absurd h (by decide), ?_⟩
  exact (((h_part1 0).smul hc0).add ((h_part1 1).smul hc1)).add ((h_part1 2).smul hc2)

lemma partialDeriv_second_spectralPoissonSolver (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (hv : SpectralH2Divergence L v) (i : Fin 3) (x : Vec3) :
    partialDeriv i (partialDeriv i (spectralPoissonSolver L v)) x =
      ∑' k : Mode3,
        (if k = 0 then 0 else -(fourierDivCoeff L v k / laplaceEigenval L k)) *
          (-waveVec L k i * (waveVec L k i * Real.cos (phaseAngle L k x))) := by
  have h_part1 : ContDiff ℝ 1 (partialDeriv i (spectralPoissonSolver L v)) :=
    contDiff_one_of_continuous_partials
      (partialDeriv i (spectralPoissonSolver L v))
      (fun j y => ∑' k : Mode3,
        (if k = 0 then 0 else -(fourierDivCoeff L v k / laplaceEigenval L k)) *
          (-waveVec L k i * (waveVec L k j * Real.cos (phaseAngle L k y))))
      (dir_deriv_first_partial L hL v hv i)
      (continuous_second_partial_series L hL v hv i)
  exact partialDeriv_eq_deriv_line (partialDeriv i (spectralPoissonSolver L v)) i x _
    (dir_deriv_first_partial L hL v hv i i x)
    (h_part1.differentiable one_ne_zero x)

theorem spectralPoissonSolver_solves_poisson (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (hv : SpectralH2Divergence L v) (x : Vec3) (hx : x ∈ Cube3 L) :
    laplacianScalar (spectralPoissonSolver L v) x = div v x := by
  have h_abs_sum := summable_abs_fourierDivCoeff L v hv
  have h_summ_i : ∀ i : Fin 3, Summable (fun k : Mode3 =>
      (if k = 0 then 0 else -(fourierDivCoeff L v k / laplaceEigenval L k)) *
        (-waveVec L k i * (waveVec L k i * Real.cos (phaseAngle L k x)))) := by
    intro i
    refine Summable.of_norm_bounded h_abs_sum (fun k => ?_)
    by_cases hk : k = 0
    · simp [hk]
    · rw [if_neg hk, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_neg]
      have h_cos : |Real.cos (phaseAngle L k x)| ≤ 1 := Real.abs_cos_le_one _
      have h_b := coeff_mul_wave_sq_le_abs_div L hL v k hk i
      have h_nn : 0 ≤ |fourierDivCoeff L v k / laplaceEigenval L k| := abs_nonneg _
      have h_sq : |waveVec L k i| * |waveVec L k i| = (waveVec L k i) ^ 2 := by
        rw [← sq, sq_abs]
      have h_prod_le : |fourierDivCoeff L v k / laplaceEigenval L k| *
          (|waveVec L k i| * (|waveVec L k i| * |Real.cos (phaseAngle L k x)|)) ≤

          |fourierDivCoeff L v k / laplaceEigenval L k| *
          (|waveVec L k i| * |waveVec L k i|) := by
        refine mul_le_mul_of_nonneg_left ?_ h_nn
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        nlinarith [abs_nonneg (waveVec L k i)]
      rw [h_sq] at h_prod_le
      linarith
  unfold laplacianScalar
  rw [partialDeriv_second_spectralPoissonSolver L hL v hv 0 x,
      partialDeriv_second_spectralPoissonSolver L hL v hv 1 x,
      partialDeriv_second_spectralPoissonSolver L hL v hv 2 x]
  rw [← (h_summ_i 0).tsum_add (h_summ_i 1), ← ((h_summ_i 0).add (h_summ_i 1)).tsum_add (h_summ_i 2)]
  rw [hv.fourier_synthesis x hx]
  refine tsum_congr (fun k => ?_)
  by_cases hk : k = 0
  · subst hk
    simp [hv.zero_mean]
  · rw [if_neg hk]
    have h_eig_ne : laplaceEigenval L k ≠ 0 := ne_of_gt (laplaceEigenval_pos L hL k hk)
    unfold laplaceEigenval fourierCosMode
    calc -(fourierDivCoeff L v k / ((waveVec L k 0) ^ 2 + (waveVec L k 1) ^ 2 + (waveVec L k 2) ^ 2)) *
          (-waveVec L k 0 * (waveVec L k 0 * Real.cos (phaseAngle L k x))) +
        -(fourierDivCoeff L v k / ((waveVec L k 0) ^ 2 + (waveVec L k 1) ^ 2 + (waveVec L k 2) ^ 2)) *
          (-waveVec L k 1 * (waveVec L k 1 * Real.cos (phaseAngle L k x))) +
        -(fourierDivCoeff L v k / ((waveVec L k 0) ^ 2 + (waveVec L k 1) ^ 2 + (waveVec L k 2) ^ 2)) *
          (-waveVec L k 2 * (waveVec L k 2 * Real.cos (phaseAngle L k x)))
      = (fourierDivCoeff L v k / laplaceEigenval L k) * laplaceEigenval L k * Real.cos (phaseAngle L k x) := by
          unfold laplaceEigenval; ring
      _ = fourierDivCoeff L v k * Real.cos (phaseAngle L k x) := by
          rw [div_mul_cancel₀ _ h_eig_ne]

theorem spectralCubePoissonSolver (L : ℝ) (hL : 0 < L) :
    CubePoissonSolver L (Cube3 L) (spectralPoissonSolver L) where
  solver_smooth v hv := spectralPoissonSolver_smooth L hL v hv
  solves_poisson v x hv hx := spectralPoissonSolver_solves_poisson L hL v hv x hx
  zero_on_solenoidal v h_div := spectralPoissonSolver_zero_of_solenoidal L v h_div

end NavierStokesSpectralPoissonWitness

#print axioms NavierStokesSpectralPoissonWitness.spectralCubePoissonSolver
#check @NavierStokesSpectralPoissonWitness.spectralCubePoissonSolver
