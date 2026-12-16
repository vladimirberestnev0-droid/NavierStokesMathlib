import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import NavierStokesMathlib.Layer2_SpectralGalerkin.LerayAndPoisson.SpectralPoissonSolver.Basic

open Real ContinuousLinearMap

namespace NavierStokesSpectralPoissonWitness

noncomputable def waveVec (L : ℝ) (k : Mode3) : Vec3 :=
  fun i => (2 * Real.pi / L) * (k i : ℝ)

noncomputable def laplaceEigenval (L : ℝ) (k : Mode3) : ℝ :=
  (waveVec L k 0) ^ 2 + (waveVec L k 1) ^ 2 + (waveVec L k 2) ^ 2

noncomputable def phaseAngle (L : ℝ) (k : Mode3) (x : Vec3) : ℝ :=
  waveVec L k 0 * x 0 + waveVec L k 1 * x 1 + waveVec L k 2 * x 2

noncomputable def fourierCosMode (L : ℝ) (k : Mode3) (x : Vec3) : ℝ :=
  Real.cos (phaseAngle L k x)

noncomputable def phaseLinearMap (L : ℝ) (k : Mode3) : Vec3 →L[ℝ] ℝ :=
  (waveVec L k 0) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) +
  (waveVec L k 1) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) +
  (waveVec L k 2) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)
