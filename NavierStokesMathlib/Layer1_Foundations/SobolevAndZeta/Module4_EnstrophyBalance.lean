import NavierStokesMathlib.Layer1_Foundations.GeometryAndPoincare.Core
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Real MeasureTheory Filter Topology
open scoped NNReal

namespace NavierStokesSobolev3D

abbrev Vec3 := Fin 3 → ℝ

lemma finrank_vec3 : Module.finrank ℝ Vec3 = 3 := by
  simp [Vec3]

theorem sobolev_embedding_H1_to_L6_3D
    (ω : Vec3 → Vec3)
    (h_c1 : ContDiff ℝ 1 ω)
    (h_comp : HasCompactSupport ω) :
    ∃ C : ℝ≥0, eLpNorm ω 6 volume ≤ C * eLpNorm (fderiv ℝ ω) 2 volume := by
  have h_gns := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq
    (μ := volume) (u := ω) (hu := h_c1) (h2u := h_comp)
    (p := 2) (p' := 6)
    (hp := by norm_num)
    (hn := by rw [finrank_vec3]; norm_num)
    (hp' := by rw [finrank_vec3]; norm_num)
  exact ⟨_, h_gns⟩

theorem vorticity_in_L6_of_finite_dissipation
    (ω : Vec3 → Vec3)
    (h_c1 : ContDiff ℝ 1 ω)
    (h_comp : HasCompactSupport ω)
    (h_diss_fin : eLpNorm (fderiv ℝ ω) 2 volume < ⊤) :
    eLpNorm ω 6 volume < ⊤ := by
  obtain ⟨C, hC⟩ := sobolev_embedding_H1_to_L6_3D ω h_c1 h_comp
  calc
    eLpNorm ω 6 volume ≤ C * eLpNorm (fderiv ℝ ω) 2 volume := hC
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top h_diss_fin

end NavierStokesSobolev3D

#print axioms NavierStokesSobolev3D.sobolev_embedding_H1_to_L6_3D
#print axioms NavierStokesSobolev3D.vorticity_in_L6_of_finite_dissipation
