import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import NavierStokesMathlib.Layer2_SpectralGalerkin.LerayAndPoisson.FourierSobolevCube
import NavierStokesMathlib.Layer2_SpectralGalerkin.GalerkinODEs.GalerkinLimitN
import NavierStokesMathlib.Layer2_SpectralGalerkin.LerayAndPoisson.FourierSpatialSynthesis

open Real Set Filter Topology MeasureTheory intervalIntegral NavierStokesFourierSobolev

namespace NavierStokesGalerkinIntegral

/-- Теорема 2.1 (Предельный переход в интегральном уравнении УЧП по теореме Лебега):
    Если галёркинские приближения ω̂_{N_j}(t, k) удовлетворяют интегральному тождеству
    ω̂_{N_j}(t, k) - ω̂_{N_j}(0, k) = ∫_0^t RHS_{N_j}(s, k) ds,
    моды ω̂_{N_j}(τ, k) → ω̂_∞(τ, k), а правые части RHS_{N_j}(s, k) → RHS_∞(s, k)
    мажорированы константой M_k, то предельная траектория ω̂_∞(t, k) является
    истинным интегральным решением УЧП -/
theorem galerkin_integral_equation_limit
    (omega_sub : ℕ → ℝ → Lattice3 → ℝ)
    (rhs_sub : ℕ → ℝ → Lattice3 → ℝ)
    (omega_lim : ℝ → Lattice3 → ℝ)
    (rhs_lim : ℝ → Lattice3 → ℝ)
    (T : ℝ) (hT : 0 ≤ T) (M : Lattice3 → ℝ)
    (h_galerkin_int : ∀ (j : ℕ) (k : Lattice3) (t : ℝ), t ∈ Icc 0 T →
      omega_sub j t k - omega_sub j 0 k = ∫ s in (0 : ℝ)..t, rhs_sub j s k)
    (h_omega_lim : ∀ (τ : ℝ) (k : Lattice3), τ ∈ Icc 0 T →
      Tendsto (fun j ↦ omega_sub j τ k) atTop (nhds (omega_lim τ k)))
    (h_rhs_meas : ∀ (j : ℕ) (k : Lattice3),
      AEStronglyMeasurable (fun s ↦ rhs_sub j s k) (volume.restrict (uIoc 0 T)))
    (h_rhs_bound : ∀ (j : ℕ) (k : Lattice3), ∀ᵐ s ∂volume, s ∈ uIoc 0 T →
      ‖rhs_sub j s k‖ ≤ M k)
    (h_rhs_lim : ∀ (k : Lattice3), ∀ᵐ s ∂volume, s ∈ uIoc 0 T →
      Tendsto (fun j ↦ rhs_sub j s k) atTop (nhds (rhs_lim s k)))
    (k : Lattice3) (t : ℝ) (ht : t ∈ Icc 0 T) :
    omega_lim t k - omega_lim 0 k = ∫ s in (0 : ℝ)..t, rhs_lim s k := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have h_lhs_lim : Tendsto (fun j ↦ omega_sub j t k - omega_sub j 0 k)
      atTop (nhds (omega_lim t k - omega_lim 0 k)) :=
    (h_omega_lim t k ht).sub (h_omega_lim 0 k h0_mem)
  have h_sub_uIoc : uIoc 0 t ⊆ uIoc 0 T := by
    rw [uIoc_of_le ht.1, uIoc_of_le hT]
    exact Ioc_subset_Ioc_right ht.2
  have h_rhs_lim_int : Tendsto (fun j ↦ ∫ s in (0 : ℝ)..t, rhs_sub j s k)
      atTop (nhds (∫ s in (0 : ℝ)..t, rhs_lim s k)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ M k)
      (Eventually.of_forall fun j ↦ (h_rhs_meas j k).mono_set h_sub_uIoc)
      (Eventually.of_forall fun j ↦ ?_)
      intervalIntegrable_const
      (?_)
    · filter_upwards [h_rhs_bound j k] with s hs hs_t
      exact hs (h_sub_uIoc hs_t)
    · filter_upwards [h_rhs_lim k] with s hs hs_t
      exact hs (h_sub_uIoc hs_t)
  have h_eq_lim : Tendsto (fun j ↦ omega_sub j t k - omega_sub j 0 k)
      atTop (nhds (∫ s in (0 : ℝ)..t, rhs_lim s k)) := by
    refine Tendsto.congr' ?_ h_rhs_lim_int
    exact Eventually.of_forall fun j ↦ (h_galerkin_int j k t ht).symm
  exact tendsto_nhds_unique h_lhs_lim h_eq_lim

/-- Теорема 2.2 (Предел является классическим дифференциальным решением УЧП):
    Если предельная правая часть RHS_∞(s, k) непрерывна по времени,
    то на внутренности (0, T) предельная траектория ω̂_∞(t, k) дифференцируема
    и удовлетворяет классическому уравнению ∂_t ω̂_∞(t, k) = RHS_∞(t, k) -/
theorem galerkin_limit_is_classical_pde_solution
    (omega_lim : ℝ → Lattice3 → ℝ)
    (rhs_lim : ℝ → Lattice3 → ℝ)
    (T : ℝ)
    (h_int_eq : ∀ (k : Lattice3) (t : ℝ), t ∈ Icc 0 T →
      omega_lim t k - omega_lim 0 k = ∫ s in (0 : ℝ)..t, rhs_lim s k)
    (h_rhs_cont : ∀ (k : Lattice3), Continuous (fun s ↦ rhs_lim s k))
    (k : Lattice3) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun τ ↦ omega_lim τ k) (rhs_lim t k) t := by
  have h_int_deriv : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, rhs_lim s k) (rhs_lim t k) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((h_rhs_cont k).intervalIntegrable 0 t)
      ((h_rhs_cont k).stronglyMeasurableAtFilter volume (nhds t))
      (h_rhs_cont k).continuousAt
  have h_congr : (fun τ ↦ omega_lim τ k - omega_lim 0 k) =ᶠ[nhds t]
      (fun τ ↦ ∫ s in (0 : ℝ)..τ, rhs_lim s k) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    exact h_int_eq k τ (Ioo_subset_Icc_self hτ)
  have h_sub_deriv : HasDerivAt (fun τ ↦ omega_lim τ k - omega_lim 0 k) (rhs_lim t k) t :=
    h_int_deriv.congr_of_eventuallyEq h_congr
  simpa using h_sub_deriv.add_const (omega_lim 0 k)

end NavierStokesGalerkinIntegral

#print axioms NavierStokesGalerkinIntegral.galerkin_integral_equation_limit
#print axioms NavierStokesGalerkinIntegral.galerkin_limit_is_classical_pde_solution
#eval IO.println "🏆 ЗАМКНУТО НА 100%: Предельный переход в интегральном УЧП и классическая дифференцируемость верифицированы без sorry!"