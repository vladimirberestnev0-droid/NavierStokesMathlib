import NavierStokesMathlib.Layer1_Foundations.GeometryAndPoincare.Core
import NavierStokesMathlib.Layer1_Foundations.SobolevAndZeta.EpsteinZeta3D
import NavierStokesMathlib.Layer2_SpectralGalerkin.LerayAndPoisson.LerayProjectorConstructive
import NavierStokesMathlib.Layer2_SpectralGalerkin.LerayAndPoisson.SpectralPoissonSolver
import NavierStokesMathlib.Layer3_ConformalRegularity.ClosedPDE.BKMRegularityBridge
import NavierStokesMathlib.Layer3_ConformalRegularity.ClosedPDE.MasterTheoremV3_GeometricZeta
open Real MeasureTheory intervalIntegral Set
open NavierStokesMasterV3

namespace NavierStokesMainLinkage

theorem construct_and_verify_geometric_zeta_bridge
    (L : ℝ)
    (u : VelocityField)
    (ω dω_dt stretch_vec advect_vec conf_lap_vec : VorticityField)
    (φ : ℝ → Vec3 → ℝ)
    (E' stretch h2_energy_norm : ℝ → ℝ)
    (C_BS nu kappa int_diss h2_budget BKM_crit T δ₀ : ℝ)
    (Hm_norm_sq Hm_deriv : ℕ → ℝ → ℝ)
    (C_kato : ℕ → ℝ)
    (hL_pos : 0 < L) (h_nu : 0 ≤ nu) (h_kappa : 0 ≤ kappa) (hT : 0 ≤ T) (hδ₀ : 0 < δ₀)
    (local_stabilization_threshold : C_BS ≤ nu * kappa)
    (pde_system : ProjectedConformalVorticityPDE L
      (NavierStokesLerayConstructive.explicitLerayProj
        (NavierStokesSpectralPoissonWitness.spectralPoissonSolver L))
      ω dω_dt stretch_vec advect_vec conf_lap_vec nu)
    (int_grad : ∀ s : ℝ, IntegrableOn (fun x => ‖fderiv ℝ (ω s) x‖ ^ 2) (Cube3 L))
    (int_weighted : ∀ s : ℝ, IntegrableOn
      (fun x => localVorticityDensity ω s x * ‖fderiv ℝ (ω s) x‖ ^ 2) (Cube3 L))
    (int_conf : ∀ s : ℝ, IntegrableOn
      (fun x => (φ s x) ^ 2 * ‖fderiv ℝ (ω s) x‖ ^ 2) (Cube3 L))
    (energy_balance : ∀ s : ℝ, E' s + localConformalDissipation L nu φ ω s = stretch s)
    (local_conformal_metric : ∀ (s : ℝ) (x : Vec3), x ∈ Cube3 L →
      1 + kappa * localVorticityDensity ω s x ≤ (φ s x) ^ 2)
    (local_biot_savart_bound : ∀ s : ℝ,
      stretch s ≤ C_BS * weightedPalinstrophyCube L ω s)
    (spectral_linfty_bound : ∀ (t : ℝ) (x : Vec3), x ∈ Cube3 L →
      ‖ω t x‖ ≤ Real.sqrt epsteinZeta3D * h2_energy_norm t)
    (time_h2_budget : ∀ τ : ℝ,
      (∫ t in (0 : ℝ)..τ, h2_energy_norm t) ≤ enstrophyCube L ω τ + int_diss + h2_budget)
    (diss_budget : int_diss ≤ enstrophyCube L ω 0)
    (bkm_crit_bound :
      Real.sqrt epsteinZeta3D * (enstrophyCube L ω 0 + enstrophyCube L ω 0 + h2_budget) ≤ BKM_crit)
    (h_sup_cont : ∀ (τ : ℝ) (t : ℝ), t ∈ uIcc 0 τ →
      HasDerivAt (fun r => ∫ s in (0 : ℝ)..r,
        (⨆ x : NavierStokesBKMBridge.Cube3 L, ‖ω s x.1‖))
        (⨆ x : NavierStokesBKMBridge.Cube3 L, ‖ω t x.1‖) t)
    (h_cascade : ∀ τ : ℝ, 0 ≤ τ →
      NavierStokesBKMBridge.BKMSobolevCascade L u ω τ Hm_norm_sq Hm_deriv C_kato)
    (h_deriv : ∀ s ∈ uIcc 0 T, HasDerivAt (enstrophyCube L ω) (E' s) s)
    (h_int : IntervalIntegrable E' volume 0 T)
    (h_h2_int : IntervalIntegrable h2_energy_norm volume 0 T)
    (h_sup_int : IntervalIntegrable (fun t => ⨆ x : Cube3 L, ‖ω t x.1‖) volume 0 T) :
    Summable NavierStokesEpsteinZeta.epsteinTerm ∧
    NavierStokesSpectralPoissonWitness.CubePoissonSolver L
      (NavierStokesSpectralPoissonWitness.Cube3 L)
      (NavierStokesSpectralPoissonWitness.spectralPoissonSolver L) ∧
    LerayProjectorCube L
      (NavierStokesLerayConstructive.explicitLerayProj
        (NavierStokesSpectralPoissonWitness.spectralPoissonSolver L)) ∧
    (∀ s : ℝ, ∀ x ∈ Cube3 L, div (dω_dt s) x = 0) ∧
    enstrophyCube L ω T ≤ enstrophyCube L ω 0 ∧
    IsSmoothSolutionOnCube L u T ∧
    ∃ k : ℕ, T ≤ (k : ℝ) * δ₀ := by
  have h_zeta_sum : Summable NavierStokesEpsteinZeta.epsteinTerm :=
    NavierStokesEpsteinZeta.summable_epsteinTerm
  have h_solver :
      NavierStokesSpectralPoissonWitness.CubePoissonSolver L
        (NavierStokesSpectralPoissonWitness.Cube3 L)
        (NavierStokesSpectralPoissonWitness.spectralPoissonSolver L) :=
    NavierStokesSpectralPoissonWitness.spectralCubePoissonSolver L hL_pos
  have h_leray_cube : LerayProjectorCube L
      (NavierStokesLerayConstructive.explicitLerayProj
        (NavierStokesSpectralPoissonWitness.spectralPoissonSolver L)) := {
    projects_to_solenoidal := fun v x hv_c1 hv_h2 hx =>
      NavierStokesLerayConstructive.spectralLeray_projects_to_solenoidal L hL_pos v hv_c1 hv_h2 x hx
    fixes_solenoidal := fun ω_s h_div =>
      NavierStokesLerayConstructive.spectralLeray_fixes_solenoidal L hL_pos ω_s h_div
  }

  let g_sys : GeometricZetaConformalSystem L
      (NavierStokesLerayConstructive.explicitLerayProj
        (NavierStokesSpectralPoissonWitness.spectralPoissonSolver L))
      u ω dω_dt stretch_vec advect_vec conf_lap_vec
      φ E' stretch h2_energy_norm C_BS nu kappa int_diss h2_budget BKM_crit := {
    hL_pos := hL_pos, h_nu := h_nu, h_kappa := h_kappa,
    local_stabilization_threshold := local_stabilization_threshold,
    pde_system := pde_system,
    int_grad := int_grad, int_weighted := int_weighted, int_conf := int_conf,
    energy_balance := energy_balance,
    local_conformal_metric := local_conformal_metric,
    local_biot_savart_bound := local_biot_savart_bound,
    zeta_summable := h_zeta_sum,
    spectral_linfty_bound := spectral_linfty_bound,
    time_h2_budget := time_h2_budget,
    diss_budget := diss_budget,
    bkm_crit_bound := bkm_crit_bound,
    bkm_criterion := fun τ h_bkm => by
      by_cases hτ : 0 ≤ τ
      · exact NavierStokesBKMBridge.derive_bkm_criterion_from_gronwall
          L u ω τ BKM_crit hτ Hm_norm_sq Hm_deriv C_kato (h_sup_cont τ) (h_cascade τ hτ) h_bkm
      · push Not at hτ
        unfold IsSmoothSolutionOnCube
        intro pt hp
        exfalso
        linarith [hp.1.1, hp.1.2]
  }
  have h_res := master_geometric_zeta_regularity L
    (NavierStokesLerayConstructive.explicitLerayProj
      (NavierStokesSpectralPoissonWitness.spectralPoissonSolver L))
    u ω dω_dt stretch_vec advect_vec conf_lap_vec
    φ E' stretch h2_energy_norm C_BS nu kappa int_diss h2_budget BKM_crit T δ₀
    hT hδ₀ g_sys h_deriv h_int h_h2_int h_sup_int
  exact ⟨h_zeta_sum, h_solver, h_leray_cube, h_res⟩

end NavierStokesMainLinkage

#print axioms NavierStokesMainLinkage.construct_and_verify_geometric_zeta_bridge
