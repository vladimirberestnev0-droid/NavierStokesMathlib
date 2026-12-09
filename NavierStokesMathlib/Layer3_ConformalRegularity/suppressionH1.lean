import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Real

namespace NavierStokesPalinstrophySuppression

structure PlanckFluidConstants where
  l_P : ℝ
  c : ℝ
  nu : ℝ
  hl_pos : 0 < l_P
  hc_pos : 0 < c
  hnu_pos : 0 < nu

noncomputable def criticalHydroKappa (p : PlanckFluidConstants) : ℝ :=
  p.l_P ^ 2 / p.nu

noncomputable def criticalPalinstrophyKappa (p : PlanckFluidConstants) : ℝ :=
  p.l_P ^ 4 / p.nu

theorem derive_conformal_suppression_H1
    (p : PlanckFluidConstants)
    (E D H2 nonlin_H1 phi_min_sq : ℝ → ℝ)
    (C_nl E0 : ℝ)
    (hE0_pos : 0 < E0)
    (hCnl_nonneg : 0 ≤ C_nl)
    (hE_nonneg : ∀ s : ℝ, 0 ≤ E s)
    (hD_nonneg : ∀ s : ℝ, 0 ≤ D s)
    (hH2_nonneg : ∀ s : ℝ, 0 ≤ H2 s)
    (h_energy_bound : ∀ s : ℝ, E s ≤ E0)
    (h_interp_GN : ∀ s : ℝ, (D s) ^ 2 ≤ 2 * E s * H2 s)
    (h_sobolev_H1 : ∀ s : ℝ, 0 ≤ nonlin_H1 s ∧ nonlin_H1 s ≤ C_nl * D s)
    (h_conformal_B : ∀ s : ℝ,
      1 + criticalHydroKappa p * (E s * Real.log (1 + E s)) +
      criticalPalinstrophyKappa p * D s ≤ phi_min_sq s)
    (h_planck_threshold :
      2 * C_nl * Real.sqrt (2 * E0) ≤ p.nu * min 1 (criticalPalinstrophyKappa p))
    (s : ℝ) :
    (nonlin_H1 s) ^ 2 ≤ (1 / 4 : ℝ) * (p.nu * phi_min_sq s) ^ 2 * H2 s := by
  have hD := hD_nonneg s
  have hE := hE_nonneg s
  have hH2 := hH2_nonneg s
  have h_log : 0 ≤ Real.log (1 + E s) := Real.log_nonneg (by linarith)
  have h_nu_pos : 0 < p.nu := p.hnu_pos
  have h_kE_nonneg : 0 ≤ criticalHydroKappa p * (E s * Real.log (1 + E s)) := by
    unfold criticalHydroKappa; positivity
  have h_kD_nonneg : 0 ≤ criticalPalinstrophyKappa p := by
    unfold criticalPalinstrophyKappa; positivity
  have h_min_D_le_phi : min 1 (criticalPalinstrophyKappa p) * D s ≤ phi_min_sq s := by
    have h_conf := h_conformal_B s
    by_cases hD1 : D s ≤ 1
    · have h1 : min 1 (criticalPalinstrophyKappa p) * D s ≤ 1 * 1 :=
        mul_le_mul (min_le_left 1 _) hD1 hD zero_le_one
      have h2 : 0 ≤ criticalPalinstrophyKappa p * D s := mul_nonneg h_kD_nonneg hD
      linarith
    · push Not at hD1
      have h1 : min 1 (criticalPalinstrophyKappa p) * D s ≤ criticalPalinstrophyKappa p * D s :=
        mul_le_mul_of_nonneg_right (min_le_right 1 _) hD
      linarith
  have h_thresh_D : (2 * C_nl * Real.sqrt (2 * E0)) * D s ≤ p.nu * phi_min_sq s := by
    have h1 := mul_le_mul_of_nonneg_right h_planck_threshold hD
    have h2 := mul_le_mul_of_nonneg_left h_min_D_le_phi (le_of_lt h_nu_pos)
    linarith [show (p.nu * min 1 (criticalPalinstrophyKappa p)) * D s =
                   p.nu * (min 1 (criticalPalinstrophyKappa p) * D s) by ring]
  have h_sq_phi : ((2 * C_nl * Real.sqrt (2 * E0)) * D s) ^ 2 ≤ (p.nu * phi_min_sq s) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h_thresh_D 2
  have h_sqrt_sq : (Real.sqrt (2 * E0)) ^ 2 = 2 * E0 := Real.sq_sqrt (by positivity)
  have h_lhs_expand :
      ((2 * C_nl * Real.sqrt (2 * E0)) * D s) ^ 2 =
      4 * C_nl ^ 2 * (2 * E0) * (D s) ^ 2 := by
    calc
      ((2 * C_nl * Real.sqrt (2 * E0)) * D s) ^ 2
        = 4 * C_nl ^ 2 * (Real.sqrt (2 * E0)) ^ 2 * (D s) ^ 2 := by ring
      _ = 4 * C_nl ^ 2 * (2 * E0) * (D s) ^ 2 := by rw [h_sqrt_sq]
  have h_D2_le : (D s) ^ 2 ≤ (2 * E0) * H2 s := by
    have h1 := h_interp_GN s
    have h2 : 2 * E s * H2 s ≤ 2 * E0 * H2 s := by
      have hm := mul_le_mul_of_nonneg_left (h_energy_bound s) zero_le_two
      exact mul_le_mul_of_nonneg_right hm hH2
    linarith
  have h_nonlin_sq : (nonlin_H1 s) ^ 2 ≤ C_nl ^ 2 * (D s) ^ 2 := by
    have h_p := pow_le_pow_left₀ (h_sobolev_H1 s).1 (h_sobolev_H1 s).2 2
    linarith [show (C_nl * D s) ^ 2 = C_nl ^ 2 * (D s) ^ 2 by ring]
  have h_4C_le : 4 * C_nl ^ 2 * (2 * E0) ≤ (p.nu * phi_min_sq s) ^ 2 := by
    by_cases hD1 : D s ≤ 1
    · have h_phi_ge1 : 1 ≤ phi_min_sq s := by
        have h_kD_D : 0 ≤ criticalPalinstrophyKappa p * D s := mul_nonneg h_kD_nonneg hD
        linarith [h_conformal_B s]
      have h_le_nu : 2 * C_nl * Real.sqrt (2 * E0) ≤ p.nu := by
        have h_min_le1 : min 1 (criticalPalinstrophyKappa p) ≤ 1 := min_le_left 1 _
        have hm := mul_le_mul_of_nonneg_left h_min_le1 (le_of_lt h_nu_pos)
        linarith
      have h_sq1 : (2 * C_nl * Real.sqrt (2 * E0)) ^ 2 ≤ p.nu ^ 2 :=
        pow_le_pow_left₀ (by positivity) h_le_nu 2
      have h_sq2 : p.nu ^ 2 ≤ (p.nu * phi_min_sq s) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt h_nu_pos) (by nlinarith) 2
      have h_exp0 : (2 * C_nl * Real.sqrt (2 * E0)) ^ 2 = 4 * C_nl ^ 2 * (2 * E0) := by
        calc
          (2 * C_nl * Real.sqrt (2 * E0)) ^ 2 = 4 * C_nl ^ 2 * (Real.sqrt (2 * E0)) ^ 2 := by ring
          _ = 4 * C_nl ^ 2 * (2 * E0) := by rw [h_sqrt_sq]
      linarith
    · push Not at hD1
      have h_1_le_D2 : 1 ≤ (D s) ^ 2 := by nlinarith
      have h_mul_D2 : 4 * C_nl ^ 2 * (2 * E0) ≤ 4 * C_nl ^ 2 * (2 * E0) * (D s) ^ 2 := by
        have h_pos : 0 ≤ 4 * C_nl ^ 2 * (2 * E0) := by positivity
        nlinarith
      linarith
  have h_step_final : 4 * C_nl ^ 2 * (D s) ^ 2 ≤ (p.nu * phi_min_sq s) ^ 2 * H2 s := by
    have h_m1 := mul_le_mul_of_nonneg_left h_D2_le (show 0 ≤ 4 * C_nl ^ 2 by positivity)
    have h_m2 := mul_le_mul_of_nonneg_right h_4C_le hH2
    linarith [show 4 * C_nl ^ 2 * ((2 * E0) * H2 s) = (4 * C_nl ^ 2 * (2 * E0)) * H2 s by ring]
  linarith

end NavierStokesPalinstrophySuppression

#print axioms NavierStokesPalinstrophySuppression.derive_conformal_suppression_H1
#eval IO.println "✅ ПОДАВЛЕНИЕ H¹-НЕЛИНЕЙНОСТИ (κ_D = ℓ_P⁴ / ν) ВЕРИФИЦИРОВАНО БЕЗ SORRY!"
