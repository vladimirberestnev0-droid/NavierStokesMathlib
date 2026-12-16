import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.ContDiff.Basic
import NavierStokesMathlib.Layer1_Foundations.SobolevAndZeta.EpsteinZeta3D
import NavierStokesMathlib.Layer2_SpectralGalerkin.LerayAndPoisson.SpectralPoissonSolver.Eigen

open MeasureTheory

namespace NavierStokesSpectralPoissonWitness

noncomputable def fourierDivCoeff (L : ℝ) (v : Vec3 → Vec3) (k : Mode3) : ℝ :=
  (2 / L) ^ 3 * ∫ y in Cube3 L, div v y * fourierCosMode L k y

noncomputable def spectralPoissonSolver (L : ℝ) (v : Vec3 → Vec3) : Vec3 → ℝ :=
  fun x => ∑' k : Mode3, if k = 0 then 0 else
    - (fourierDivCoeff L v k / laplaceEigenval L k) * fourierCosMode L k x

structure SpectralH2Divergence (L : ℝ) (v : Vec3 → Vec3) : Prop where
  zero_mean : fourierDivCoeff L v 0 = 0
  h2_summable : Summable (fun k : Mode3 =>
    (1 + NavierStokesEpsteinZeta.latticeNormSq k) ^ 2 * (fourierDivCoeff L v k) ^ 2)
  fourier_synthesis : ∀ x ∈ Cube3 L,
    div v x = ∑' k : Mode3, fourierDivCoeff L v k * fourierCosMode L k x

structure CubePoissonSolver
    (L : ℝ)
    (Cube : Set Vec3)
    (poissonSolver : (Vec3 → Vec3) → (Vec3 → ℝ)) : Prop where
  solver_smooth : ∀ v : Vec3 → Vec3, SpectralH2Divergence L v → ContDiff ℝ 2 (poissonSolver v)
  solves_poisson : ∀ (v : Vec3 → Vec3) (x : Vec3),
    SpectralH2Divergence L v → x ∈ Cube → laplacianScalar (poissonSolver v) x = div v x
  zero_on_solenoidal : ∀ v : Vec3 → Vec3,
    (∀ x ∈ Cube, div v x = 0) → poissonSolver v = 0

lemma fourierDivCoeff_zero_of_solenoidal (L : ℝ) (v : Vec3 → Vec3)
    (h_div : ∀ x ∈ Cube3 L, div v x = 0) (k : Mode3) :
    fourierDivCoeff L v k = 0 := by
  unfold fourierDivCoeff
  have h_ae : ∀ᵐ y ∂(volume.restrict (Cube3 L)),
      div v y * fourierCosMode L k y = 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Cube3 L)] with y hy
    rw [h_div y hy, zero_mul]
  have h_int : ∫ y in Cube3 L, div v y * fourierCosMode L k y = 0 := by
    rw [MeasureTheory.integral_congr_ae h_ae, MeasureTheory.integral_zero]
  rw [h_int, mul_zero]

theorem spectralPoissonSolver_zero_of_solenoidal (L : ℝ) (v : Vec3 → Vec3)
    (h_div : ∀ x ∈ Cube3 L, div v x = 0) :
    spectralPoissonSolver L v = 0 := by
  ext x
  unfold spectralPoissonSolver
  simp only [Pi.zero_apply]
  have h_coeff : ∀ k : Mode3, fourierDivCoeff L v k = 0 :=
    fun k => fourierDivCoeff_zero_of_solenoidal L v h_div k
  simp [h_coeff]

end NavierStokesSpectralPoissonWitness
