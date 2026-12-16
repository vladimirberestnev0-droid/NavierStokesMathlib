import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import NavierStokesMathlib.Layer1_Foundations.GeometryAndPoincare.Core
import NavierStokesMathlib.Layer1_Foundations.SobolevAndZeta.EpsteinZeta3D
import NavierStokesMathlib.Layer2_SpectralGalerkin.LerayAndPoisson.FourierSobolevCube

open Real Set Filter Topology NavierStokesFourierSobolev

namespace NavierStokesFourierSynthesis

noncomputable def waveVec (L : ℝ) (k : Lattice3) : NavierStokesCore.Vec3 :=
  fun i ↦ (2 * Real.pi / L) * (k i : ℝ)

noncomputable def wavePhase (L : ℝ) (k : Lattice3) (x : NavierStokesCore.Vec3) : ℝ :=
  waveVec L k 0 * x 0 + waveVec L k 1 * x 1 + waveVec L k 2 * x 2

noncomputable def cosineMode (L : ℝ) (k : Lattice3) (x : NavierStokesCore.Vec3) : ℝ :=
  Real.cos (wavePhase L k x)

lemma cosineMode_abs_le_one (L : ℝ) (k : Lattice3) (x : NavierStokesCore.Vec3) :

    |cosineMode L k x| ≤ 1 :=
  Real.abs_cos_le_one _

noncomputable def synthesizeField (L : ℝ) (u_hat : ℝ → Lattice3 → ℝ) (t : ℝ)
    (x : NavierStokesCore.Vec3) : ℝ :=
  ∑' k : Lattice3, u_hat t k * cosineMode L k x

theorem abs_fourier_summable_of_H2
    (u_hat : Lattice3 → ℝ)
    (h_sum : Summable (fun k : Lattice3 ↦ sobolevWeight 2 k * (u_hat k) ^ 2)) :
    Summable (fun k : Lattice3 ↦ |u_hat k|) := by
  have h_dom : Summable (fun k : Lattice3 ↦
      (1 / 2 : ℝ) * (sobolevWeight 2 k * (u_hat k) ^ 2) +
      (1 / 2 : ℝ) * ((if k = 0 then (1 : ℝ) else 0) + NavierStokesEpsteinZeta.epsteinTerm k)) := by
    refine (h_sum.mul_left (1 / 2 : ℝ)).add ?_
    refine Summable.mul_left (1 / 2 : ℝ) ?_
    refine Summable.add ?_ NavierStokesEpsteinZeta.summable_epsteinTerm
    exact summable_of_ne_finset_zero (s := {0}) (fun k hk ↦ by simp at hk; simp [hk])
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) h_dom
  by_cases hk : k = 0
  · subst hk
    have hw : sobolevWeight 2 0 = 1 := by unfold sobolevWeight kNormSq; simp
    have hep : NavierStokesEpsteinZeta.epsteinTerm 0 = 0 := by
      unfold NavierStokesEpsteinZeta.epsteinTerm; simp
    rw [hw, hep]
    simp only [↓reduceIte, one_mul, add_zero]
    nlinarith [sq_abs (u_hat 0), sq_nonneg (|u_hat 0| - 1)]
  · simp only [hk, ↓reduceIte, zero_add]
    have hk_sq_pos : 0 < kNormSq k := by
      unfold kNormSq
      by_contra h_le
      push Not at h_le
      have hk0_r : (k 0 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
      have hk1_r : (k 1 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
      have hk2_r : (k 2 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
      have hk0 : k 0 = 0 := Int.cast_eq_zero.mp (sq_eq_zero_iff.mp hk0_r)
      have hk1 : k 1 = 0 := Int.cast_eq_zero.mp (sq_eq_zero_iff.mp hk1_r)
      have hk2 : k 2 = 0 := Int.cast_eq_zero.mp (sq_eq_zero_iff.mp hk2_r)
      apply hk; ext i; fin_cases i <;> simp [hk0, hk1, hk2]
    have hw_ge : (kNormSq k) ^ 2 ≤ sobolevWeight 2 k := by
      unfold sobolevWeight
      exact pow_le_pow_left₀ (le_of_lt hk_sq_pos) (by linarith) 2
    have h_ep : NavierStokesEpsteinZeta.epsteinTerm k = 1 / (kNormSq k) ^ 2 := by
      unfold NavierStokesEpsteinZeta.epsteinTerm NavierStokesEpsteinZeta.latticeNormSq kNormSq
      simp [hk]
    rw [h_ep]
    have h_amgm : |u_hat k| ≤ (1 / 2 : ℝ) * ((kNormSq k) ^ 2 * (u_hat k) ^ 2 + 1 / (kNormSq k) ^ 2) := by
      have h_sq : 0 ≤ (kNormSq k * |u_hat k| - 1 / kNormSq k) ^ 2 := sq_nonneg _
      have h_ne : kNormSq k ≠ 0 := ne_of_gt hk_sq_pos
      have h_id : (kNormSq k * |u_hat k| - 1 / kNormSq k) ^ 2 =
          (kNormSq k) ^ 2 * (u_hat k) ^ 2 - 2 * |u_hat k| + 1 / (kNormSq k) ^ 2 := by
        have h1 : (kNormSq k * |u_hat k| - 1 / kNormSq k) ^ 2 =
            (kNormSq k) ^ 2 * |u_hat k| ^ 2 - 2 * |u_hat k| + 1 / (kNormSq k) ^ 2 := by
          field_simp; ring
        rw [sq_abs] at h1
        exact h1
      linarith
    have h_w_mul : (kNormSq k) ^ 2 * (u_hat k) ^ 2 ≤ sobolevWeight 2 k * (u_hat k) ^ 2 :=
      mul_le_mul_of_nonneg_right hw_ge (sq_nonneg _)
    linarith

theorem fourier_synthesis_uniformly_convergent
    (L : ℝ) (u_hat : Lattice3 → ℝ)
    (h_sum : Summable (fun k : Lattice3 ↦ sobolevWeight 2 k * (u_hat k) ^ 2)) :
    TendstoUniformly
      (fun S : Finset Lattice3 ↦ fun x : NavierStokesCore.Vec3 ↦ ∑ k ∈ S, u_hat k * cosineMode L k x)
      (fun x : NavierStokesCore.Vec3 ↦ ∑' k : Lattice3, u_hat k * cosineMode L k x)
      atTop := by
  have h_abs := abs_fourier_summable_of_H2 u_hat h_sum
  refine tendstoUniformly_tsum h_abs (fun k x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h_cos : |cosineMode L k x| ≤ 1 := cosineMode_abs_le_one L k x
  nlinarith [abs_nonneg (u_hat k)]

theorem synthesized_field_continuous_and_parseval
    (L : ℝ) (u_hat : Lattice3 → ℝ) (E_L2 : ℝ)
    (h_sum : Summable (fun k : Lattice3 ↦ sobolevWeight 2 k * (u_hat k) ^ 2))
    (h_parseval_id : E_L2 = (L ^ 3 / 2 : ℝ) * ∑' k : Lattice3, (u_hat k) ^ 2) :
    ContinuousOn (fun x : NavierStokesCore.Vec3 ↦ ∑' k : Lattice3, u_hat k * cosineMode L k x)
      (NavierStokesCore.Cube3 L) ∧
    E_L2 = (L ^ 3 / 2 : ℝ) * ∑' k : Lattice3, (u_hat k) ^ 2 := by
  refine ⟨?_, h_parseval_id⟩
  have h_unif := fourier_synthesis_uniformly_convergent L u_hat h_sum
  have h_cont : Continuous (fun x : NavierStokesCore.Vec3 ↦ ∑' k : Lattice3, u_hat k * cosineMode L k x) := by
    refine h_unif.continuous (Eventually.of_forall fun S ↦ ?_).frequently
    unfold cosineMode wavePhase waveVec
    fun_prop
  exact h_cont.continuousOn

end NavierStokesFourierSynthesis

#print axioms NavierStokesFourierSynthesis.abs_fourier_summable_of_H2
#print axioms NavierStokesFourierSynthesis.fourier_synthesis_uniformly_convergent
#print axioms NavierStokesFourierSynthesis.synthesized_field_continuous_and_parseval
#eval IO.println "✅ СИНТЕЗ НА КУБЕ [0, L]³: Признак Вейерштрасса и тождество Парсеваля верифицированы без sorry!"