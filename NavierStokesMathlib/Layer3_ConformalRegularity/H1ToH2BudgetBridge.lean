import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import NavierStokesMathlib.Layer3_ConformalRegularity.suppressionH1
import NavierStokesMathlib.Layer3_ConformalRegularity.BiotSavartSobolevBound

open Real MeasureTheory intervalIntegral Set
open NavierStokesPalinstrophySuppression NavierStokesH2Budget

namespace NavierStokesH1ToH2Bridge

theorem nonlinear_absorption_from_conformal_H1
    (p : PlanckFluidConstants)
    (E D H2 nonlin_H1 phi_min_sq : ℝ → ℝ)
    (C_nl E0 c_P : ℝ)
    (hE0_pos : 0 < E0)
    (hCnl_nonneg : 0 ≤ C_nl)
    (hcP_pos : 0 < c_P)
    (hE_nonneg : ∀ s : ℝ, 0 ≤ E s)
    (hD_nonneg : ∀ s : ℝ, 0 ≤ D s)
    (hH2_nonneg : ∀ s : ℝ, 0 ≤ H2 s)
    (h_energy_bound : ∀ s : ℝ, E s ≤ E0)
    (h_interp_GN : ∀ s : ℝ, (D s) ^ 2 ≤ 2 * E s * H2 s)
    (h_poincare_D : ∀ s : ℝ, c_P * D s ≤ H2 s)
    (h_sobolev_H1 : ∀ s : ℝ, 0 ≤ nonlin_H1 s ∧ nonlin_H1 s ≤ C_nl * D s)
    (h_conformal_B : ∀ s : ℝ,
      1 + criticalHydroKappa p * (E s * Real.log (1 + E s)) +
      criticalPalinstrophyKappa p * D s ≤ phi_min_sq s)
    (h_planck_threshold :
      2 * C_nl * Real.sqrt (2 * E0) ≤ p.nu * min 1 (criticalPalinstrophyKappa p))
    (h_linear_threshold : 2 * C_nl ≤ p.nu * c_P)
    (s : ℝ) :
    nonlin_H1 s ≤ (1 / 2 : ℝ) * (p.nu * phi_min_sq s * H2 s) := by
  have hD := hD_nonneg s
  have hE := hE_nonneg s
  have hH2 := hH2_nonneg s
  have _h_quad := derive_conformal_suppression_H1 p E D H2 nonlin_H1 phi_min_sq C_nl E0
    hE0_pos hCnl_nonneg hE_nonneg hD_nonneg hH2_nonneg h_energy_bound h_interp_GN
    h_sobolev_H1 h_conformal_B h_planck_threshold s
  have h_log_nonneg : 0 ≤ Real.log (1 + E s) := Real.log_nonneg (by linarith)
  have h_kE_nonneg : 0 ≤ criticalHydroKappa p * (E s * Real.log (1 + E s)) := by
    unfold criticalHydroKappa
    have hl := p.hl_pos
    have hnu := p.hnu_pos
    positivity
  have h_kD_nonneg : 0 ≤ criticalPalinstrophyKappa p * D s := by
    unfold criticalPalinstrophyKappa
    have hl := p.hl_pos
    have hnu := p.hnu_pos
    positivity
  have h_phi_ge_one : 1 ≤ phi_min_sq s := by linarith [h_conformal_B s]
  have h1 : nonlin_H1 s ≤ C_nl * D s := (h_sobolev_H1 s).2
  have h2 : c_P * nonlin_H1 s ≤ C_nl * (c_P * D s) := by
    have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hcP_pos)
    linarith [show c_P * (C_nl * D s) = C_nl * (c_P * D s) by ring]
  have h3 : C_nl * (c_P * D s) ≤ C_nl * H2 s :=
    mul_le_mul_of_nonneg_left (h_poincare_D s) hCnl_nonneg
  have h4 : 2 * (c_P * nonlin_H1 s) ≤ (p.nu * c_P) * H2 s := by
    have hm := mul_le_mul_of_nonneg_right h_linear_threshold hH2
    linarith
  have h5 : (p.nu * c_P) * H2 s ≤ (p.nu * c_P) * (phi_min_sq s * H2 s) := by
    have hnu := p.hnu_pos
    have h_pref_nonneg : 0 ≤ p.nu * c_P := by positivity
    have h_phi_H2 : H2 s ≤ phi_min_sq s * H2 s := by nlinarith
    exact mul_le_mul_of_nonneg_left h_phi_H2 h_pref_nonneg
  have h_scaled : c_P * (2 * nonlin_H1 s) ≤ c_P * (p.nu * phi_min_sq s * H2 s) := by
    linarith [show c_P * (2 * nonlin_H1 s) = 2 * (c_P * nonlin_H1 s) by ring,
              show c_P * (p.nu * phi_min_sq s * H2 s) = (p.nu * c_P) * (phi_min_sq s * H2 s) by ring]
  have h_cancel : 2 * nonlin_H1 s ≤ p.nu * phi_min_sq s * H2 s :=
    le_of_mul_le_mul_left h_scaled hcP_pos
  linarith

structure ConformalH1ToH2ClosedSystem
    (p : PlanckFluidConstants)
    (E D D' H2 nonlin_H1 phi_min_sq : ℝ → ℝ)
    (C_nl E0 c_P : ℝ) : Prop where
  hE0_pos : 0 < E0
  hCnl_nonneg : 0 ≤ C_nl
  hcP_pos : 0 < c_P
  hE_nonneg : ∀ s : ℝ, 0 ≤ E s
  hD_nonneg : ∀ s : ℝ, 0 ≤ D s
  hH2_nonneg : ∀ s : ℝ, 0 ≤ H2 s
  h_energy_bound : ∀ s : ℝ, E s ≤ E0
  h_interp_GN : ∀ s : ℝ, (D s) ^ 2 ≤ 2 * E s * H2 s
  h_poincare_D : ∀ s : ℝ, c_P * D s ≤ H2 s
  h_sobolev_H1 : ∀ s : ℝ, 0 ≤ nonlin_H1 s ∧ nonlin_H1 s ≤ C_nl * D s
  h_conformal_B : ∀ s : ℝ,
    1 + criticalHydroKappa p * (E s * Real.log (1 + E s)) +
    criticalPalinstrophyKappa p * D s ≤ phi_min_sq s
  h_planck_threshold :
    2 * C_nl * Real.sqrt (2 * E0) ≤ p.nu * min 1 (criticalPalinstrophyKappa p)
  h_linear_threshold : 2 * C_nl ≤ p.nu * c_P
  palinstrophy_ode : ∀ s : ℝ,
    D' s + p.nu * phi_min_sq s * H2 s ≤ nonlin_H1 s

theorem derive_closed_h2_budget_from_conformal_H1
    (p : PlanckFluidConstants)
    (E D D' H2 nonlin_H1 phi_min_sq : ℝ → ℝ)
    (C_nl E0 c_P T : ℝ)
    (hT : 0 ≤ T)
    (h_sys : ConformalH1ToH2ClosedSystem p E D D' H2 nonlin_H1 phi_min_sq C_nl E0 c_P)
    (h_deriv_D : ∀ s ∈ uIcc 0 T, HasDerivAt D (D' s) s)
    (h_int_D' : IntervalIntegrable D' volume 0 T)
    (h_int_H2 : IntervalIntegrable H2 volume 0 T) :
    D T ≤ D 0 ∧
    (∫ s in (0 : ℝ)..T, H2 s) ≤ (2 / p.nu) * D 0 := by
  let pal_sys : HigherOrderPalinstrophySystem
      E D D' H2 nonlin_H1 phi_min_sq p.nu (criticalHydroKappa p) := {
    h_nu_pos := p.hnu_pos
    h_kappa_nonneg := by
      unfold criticalHydroKappa
      have hl := p.hl_pos
      have hnu := p.hnu_pos
      positivity
    hE_nonneg := h_sys.hE_nonneg
    hD_nonneg := h_sys.hD_nonneg
    hH2_nonneg := h_sys.hH2_nonneg
    palinstrophy_balance := h_sys.palinstrophy_ode
    conformal_amplification := fun s ↦ by
      have hD := h_sys.hD_nonneg s
      have h_kD : 0 ≤ criticalPalinstrophyKappa p * D s := by
        unfold criticalPalinstrophyKappa
        have hl := p.hl_pos
        have hnu := p.hnu_pos
        positivity
      linarith [h_sys.h_conformal_B s]
    nonlinear_absorption_H1 := fun s ↦
      nonlinear_absorption_from_conformal_H1 p E D H2 nonlin_H1 phi_min_sq C_nl E0 c_P
        h_sys.hE0_pos h_sys.hCnl_nonneg h_sys.hcP_pos h_sys.hE_nonneg h_sys.hD_nonneg
        h_sys.hH2_nonneg h_sys.h_energy_bound h_sys.h_interp_GN h_sys.h_poincare_D
        h_sys.h_sobolev_H1 h_sys.h_conformal_B h_sys.h_planck_threshold
        h_sys.h_linear_threshold s
  }
  exact derive_h2_budget_from_pde E D D' H2 nonlin_H1 phi_min_sq p.nu (criticalHydroKappa p) T
    hT pal_sys h_deriv_D h_int_D' h_int_H2

theorem witness_closed_h1_to_h2_budget :
    ∃ (p : PlanckFluidConstants)
      (E D D' H2 nonlin_H1 phi_min_sq : ℝ → ℝ)
      (C_nl E0 c_P : ℝ),
      0 < D 0 ∧
      ConformalH1ToH2ClosedSystem p E D D' H2 nonlin_H1 phi_min_sq C_nl E0 c_P ∧
      (∀ s : ℝ, nonlin_H1 s ≤ (1 / 2 : ℝ) * (p.nu * phi_min_sq s * H2 s)) := by
  let p : PlanckFluidConstants := {
    l_P := 1
    c := 1
    nu := 4
    hl_pos := zero_lt_one
    hc_pos := zero_lt_one
    hnu_pos := by norm_num
  }
  let E_fn : ℝ → ℝ := fun _ ↦ 1
  let D_fn : ℝ → ℝ := fun _ ↦ 1
  let D'_fn : ℝ → ℝ := fun _ ↦ -6
  let H2_fn : ℝ → ℝ := fun _ ↦ 1
  let nl_fn : ℝ → ℝ := fun _ ↦ 1 / 4
  let phi_fn : ℝ → ℝ := fun s ↦
    1 + criticalHydroKappa p * (E_fn s * Real.log (1 + E_fn s)) +
    criticalPalinstrophyKappa p * D_fn s
  have h_sys : ConformalH1ToH2ClosedSystem p E_fn D_fn D'_fn H2_fn nl_fn phi_fn (1 / 4) 1 1 := {
    hE0_pos := zero_lt_one
    hCnl_nonneg := by norm_num
    hcP_pos := zero_lt_one
    hE_nonneg := fun _ ↦ zero_le_one
    hD_nonneg := fun _ ↦ zero_le_one
    hH2_nonneg := fun _ ↦ zero_le_one
    h_energy_bound := fun _ ↦ le_rfl
    h_interp_GN := fun _ ↦ by dsimp [D_fn, E_fn, H2_fn]; norm_num
    h_poincare_D := fun _ ↦ by dsimp [D_fn, H2_fn]; norm_num
    h_sobolev_H1 := fun _ ↦ by dsimp [nl_fn, D_fn]; constructor <;> norm_num
    h_conformal_B := fun _ ↦ le_rfl
    h_planck_threshold := by
      unfold criticalPalinstrophyKappa
      dsimp [p]
      have h_sqrt2 : Real.sqrt 2 ≤ 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have h_min : min (1 : ℝ) (1 ^ 4 / 4) = 1 / 4 := by norm_num
      rw [h_min, mul_one]
      linarith
    h_linear_threshold := by dsimp [p]; norm_num
    palinstrophy_ode := fun s ↦ by
      dsimp [D'_fn, phi_fn, H2_fn, nl_fn, E_fn, D_fn]
      unfold criticalHydroKappa criticalPalinstrophyKappa
      dsimp [p]
      have h_log_le : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      norm_num
      ring_nf
      linarith
  }
  refine ⟨p, E_fn, D_fn, D'_fn, H2_fn, nl_fn, phi_fn, (1 / 4), 1, 1, zero_lt_one, h_sys, ?_⟩
  intro s
  exact nonlinear_absorption_from_conformal_H1 p E_fn D_fn H2_fn nl_fn phi_fn (1 / 4) 1 1
    h_sys.hE0_pos h_sys.hCnl_nonneg h_sys.hcP_pos h_sys.hE_nonneg h_sys.hD_nonneg
    h_sys.hH2_nonneg h_sys.h_energy_bound h_sys.h_interp_GN h_sys.h_poincare_D
    h_sys.h_sobolev_H1 h_sys.h_conformal_B h_sys.h_planck_threshold
    h_sys.h_linear_threshold s

end NavierStokesH1ToH2Bridge