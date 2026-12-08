import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Real MeasureTheory intervalIntegral Set

namespace NavierStokesCore

abbrev Vec3 := Fin 3 → ℝ
abbrev Lattice3 := Fin 3 → ℤ
abbrev VelocityField := ℝ → Vec3 → Vec3
abbrev VorticityField := ℝ → Vec3 → Vec3

def Cube3 (L : ℝ) : Set Vec3 :=
  Set.pi univ (fun _ : Fin 3 => Icc 0 L)

noncomputable def basisVec (i : Fin 3) : Vec3 :=
  Pi.single i 1

noncomputable def partialDeriv (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ f x (basisVec i)

noncomputable def partialVec (i j : Fin 3) (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  partialDeriv i (fun y => v y j) x

noncomputable def div (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  partialVec 0 0 v x + partialVec 1 1 v x + partialVec 2 2 v x

noncomputable def curl (u : Vec3 → Vec3) (x : Vec3) : Vec3
  | 0 => partialVec 1 2 u x - partialVec 2 1 u x
  | 1 => partialVec 2 0 u x - partialVec 0 2 u x
  | 2 => partialVec 0 1 u x - partialVec 1 0 u x

noncomputable def enstrophyCube (L : ℝ) (ω : VorticityField) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Cube3 L, ‖ω s x‖ ^ 2

noncomputable def palinstrophyCube (L : ℝ) (ω : VorticityField) (s : ℝ) : ℝ :=
  ∫ x in Cube3 L, ‖fderiv ℝ (ω s) x‖ ^ 2

def IsSmoothSolutionOnCube (L : ℝ) (u : VelocityField) (T : ℝ) : Prop :=
  ContDiffOn ℝ ⊤ (fun p : ℝ × Vec3 => u p.1 p.2) (Icc 0 T ×ˢ Cube3 L)

noncomputable def bkmCubeIntegral (L : ℝ) (ω : VorticityField) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (⨆ x : Cube3 L, ‖ω t x.1‖)

end NavierStokesCore