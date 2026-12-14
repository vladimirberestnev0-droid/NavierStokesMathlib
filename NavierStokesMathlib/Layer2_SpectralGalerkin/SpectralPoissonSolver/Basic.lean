import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Order.Interval.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set

namespace NavierStokesSpectralPoissonWitness

abbrev Vec3 := Fin 3 → ℝ
abbrev Mode3 := Fin 3 → ℤ

noncomputable def basisVec (i : Fin 3) : Vec3 := Pi.single i 1

noncomputable def partialDeriv (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ f x (basisVec i)

noncomputable def partialVec (i j : Fin 3) (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  partialDeriv i (fun y => v y j) x

noncomputable def div (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  partialVec 0 0 v x + partialVec 1 1 v x + partialVec 2 2 v x

noncomputable def laplacianScalar (ψ : Vec3 → ℝ) (x : Vec3) : ℝ :=
  partialDeriv 0 (partialDeriv 0 ψ) x +
  partialDeriv 1 (partialDeriv 1 ψ) x +
  partialDeriv 2 (partialDeriv 2 ψ) x

def Cube3 (L : ℝ) : Set Vec3 :=
  Set.pi Set.univ (fun _ : Fin 3 => Set.Icc 0 L)

lemma measurableSet_Cube3 (L : ℝ) : MeasurableSet (Cube3 L) := by
  unfold Cube3
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

end NavierStokesSpectralPoissonWitness
