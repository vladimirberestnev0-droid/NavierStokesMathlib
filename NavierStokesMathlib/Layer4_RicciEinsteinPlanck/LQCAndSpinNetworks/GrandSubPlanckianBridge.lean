import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import NavierStokesMathlib.Layer4_RicciEinsteinPlanck.LQCAndSpinNetworks.SubPlanckianThermodynamics
import NavierStokesMathlib.Layer4_RicciEinsteinPlanck.LQCAndSpinNetworks.DiscreteQuantumLaplacian
import NavierStokesMathlib.Layer4_RicciEinsteinPlanck.GravitationalWaveEchoes.GravitationalWaveEchoUnitarity

open Real
open NavierStokesSubPlanckianThermo NavierStokesDiscreteQuantum NavierStokesGWEchoUnitarity

namespace NavierStokesGrandSubPlanckian

structure GrandSubPlanckianSystem
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : PlanckSpinNetwork V)
    (a_fn : ℝ → ℝ)
    (a_min a_dot nu T_eff D gamma_P Gamma_vac S_geom_dot d_max A_in_sq A_ref_sq : ℝ) : Prop where
  hamin_pos : a_min > 0
  h_core_lower : ∀ t : ℝ, a_min ≤ a_fn t
  hd_max_bound : ∀ i : V, nodeDegree G i ≤ d_max
  thermo_sys : SubPlanckianThermoSystem G.l_P (a_fn 0) a_dot nu T_eff D gamma_P Gamma_vac S_geom_dot
  scattering_sys : MukhanovSasakiScatteringSystem A_in_sq A_ref_sq

theorem grand_subplanckian_master_bridge
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : PlanckSpinNetwork V)
    (a_fn : ℝ → ℝ)
    (a_min a_dot nu T_eff D gamma_P Gamma_vac S_geom_dot d_max A_in_sq A_ref_sq : ℝ)
    (h_sys : GrandSubPlanckianSystem G a_fn a_min a_dot nu T_eff D gamma_P Gamma_vac S_geom_dot d_max A_in_sq A_ref_sq)
    (f : V → ℝ) (t delta_phi : ℝ) :
    (discreteDirichletEnergy G f ≤ (2 * d_max / G.l_P ^ 2) * discreteL2NormSq f) ∧
    (0 ≤ hydroEntropyRate nu T_eff G.l_P (a_fn 0) D +
        parkerParticleEntropyRate gamma_P (a_fn 0) a_dot Gamma_vac +
        S_geom_dot) ∧
    (0 < bekensteinHawkingThroatEntropy G.l_P a_min ∧
     bekensteinHawkingThroatEntropy G.l_P a_min ≤ bekensteinHawkingThroatEntropy G.l_P (a_fn t)) ∧
    (reflectionCoeffSq A_in_sq A_ref_sq + transmissionCoeffSq A_in_sq = 1 ∧
     gwEchoPowerModulation (Real.sqrt (reflectionCoeffSq A_in_sq A_ref_sq)) delta_phi ≤ 4) := by
  constructor
  · exact discrete_planck_laplacian_uv_cutoff G d_max h_sys.hd_max_bound f
  · constructor
    · exact generalized_second_law_subplanckian G.l_P (a_fn 0) a_dot nu T_eff D gamma_P Gamma_vac S_geom_dot
        h_sys.thermo_sys
    · constructor
      · exact no_information_loss_unitary_bounce G.l_P a_min a_fn G.hl_pos h_sys.hamin_pos
          h_sys.h_core_lower t
      · have h_unit := wronskian_scattering_unitarity A_in_sq A_ref_sq h_sys.scattering_sys
        have h_R_nn : 0 ≤ Real.sqrt (reflectionCoeffSq A_in_sq A_ref_sq) := Real.sqrt_nonneg _
        have h_R_le : Real.sqrt (reflectionCoeffSq A_in_sq A_ref_sq) ≤ 1 :=
          Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith [h_unit.2.2]⟩
        have h_env := (gw_echo_power_spectrum_envelope
          (Real.sqrt (reflectionCoeffSq A_in_sq A_ref_sq)) delta_phi h_R_nn h_R_le).2.2
        exact ⟨h_unit.1, h_env⟩

theorem witness_grand_subplanckian_bridge :
    ∃ (G : PlanckSpinNetwork (Fin 2)) (a_fn : ℝ → ℝ)
      (a_min a_dot nu T_eff D gamma_P Gamma_vac S_geom_dot d_max A_in_sq A_ref_sq : ℝ),
      subPlanckConformalFactorSq G.l_P (a_fn 0) < 0 ∧
      GrandSubPlanckianSystem G a_fn a_min a_dot nu T_eff D gamma_P Gamma_vac S_geom_dot d_max A_in_sq A_ref_sq := by
  obtain ⟨l_P_w, a_w, adot_w, nu_w, T_w, D_w, gam_w, Gam_w, Sg_w, h_phi_neg, _, _, h_thermo, _⟩ :=
    witness_subplanckian_thermodynamics
  obtain ⟨Ain_w, Aref_w, h_scat, _, _, _⟩ := witness_gw_echo_unitarity
  let G1 : PlanckSpinNetwork (Fin 2) := {
    l_P := l_P_w
    hl_pos := h_thermo.hl_pos
    W := fun i j ↦ if i ≠ j then 1 else 0
    hW_nonneg := fun i j ↦ by split_ifs <;> norm_num
    hW_symm := fun i j ↦ by
      by_cases h : i = j
      · subst h; simp
      · have h2 : j ≠ i := Ne.symm h
        simp [h, h2]
  }
  have hd_max : ∀ i : Fin 2, nodeDegree G1 i ≤ 1 := by
    intro i
    fin_cases i <;> simp [nodeDegree, G1, Fin.sum_univ_two]
  have h_grand : GrandSubPlanckianSystem G1 (fun _ ↦ a_w) a_w adot_w nu_w T_w D_w gam_w Gam_w Sg_w 1 Ain_w Aref_w := {
    hamin_pos := h_thermo.ha_pos
    h_core_lower := fun _ ↦ le_rfl
    hd_max_bound := hd_max
    thermo_sys := h_thermo
    scattering_sys := h_scat
  }
  exact ⟨G1, (fun _ ↦ a_w), a_w, adot_w, nu_w, T_w, D_w, gam_w, Gam_w, Sg_w, 1, Ain_w, Aref_w, h_phi_neg, h_grand⟩

end NavierStokesGrandSubPlanckian