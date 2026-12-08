import NavierStokesMathlib

open NavierStokesMathlib
open NavierStokesLerayConstructive
open NavierStokesBiotSavartBridge
open NavierStokesCube3PoincareClosed
open NavierStokesGalerkinIntegral
open NavierStokesFourierSynthesis
open NavierStokesGalerkinLimit
open NavierStokesFourierKatoPonce
open NavierStokesFourierSobolev
open NavierStokesRicciBarrier
open NavierStokesUnifiedMathlib
open NavierStokesMainLinkage
open NavierStokesH2Budget
open NavierStokesEpsteinZeta
open NavierStokesMasterV3
open NavierStokesGeometricZeta
open NavierStokesPoincare3DFubini
open NavierStokesPoincare
open NavierStokesSobolev3D
open NavierStokesGalerkinExistence
open NavierStokesConformalPDE
open NavierStokesVectorCalculus
open NavierStokesMathlibDeep

-- ============================================================
-- АУДИТ ВСЕХ КЛЮЧЕВЫХ ТЕОРЕМ
-- ============================================================

-- LerayProjectorConstructive.lean
#print axioms NavierStokesLerayConstructive.explicitLeray_projects_to_solenoidal
#print axioms NavierStokesLerayConstructive.explicitLeray_fixes_solenoidal

-- BiotSavartLogBridge.lean
#print axioms NavierStokesBiotSavartBridge.derive_biot_savart_log_bound

-- Cube3PoincareClosed.lean
#print axioms NavierStokesCube3PoincareClosed.poincare_3d_Cube3_closed

-- GalerkinIntegralLimit.lean
#print axioms NavierStokesGalerkinIntegral.galerkin_integral_equation_limit
#print axioms NavierStokesGalerkinIntegral.galerkin_limit_is_classical_pde_solution

-- FourierSpatialSynthesis.lean
#print axioms NavierStokesFourierSynthesis.abs_fourier_summable_of_H2
#print axioms NavierStokesFourierSynthesis.fourier_synthesis_uniformly_convergent
#print axioms NavierStokesFourierSynthesis.synthesized_field_continuous_and_parseval

-- GalerkinLimitN.lean
#print axioms NavierStokesGalerkinLimit.galerkin_mode_equicontinuous
#print axioms NavierStokesGalerkinLimit.galerkin_limit_preserves_sobolev_bound
#print axioms NavierStokesGalerkinLimit.galerkin_nonlinear_conv_bound

-- FourierKatoPonce.lean
#print axioms NavierStokesFourierKatoPonce.biot_savart_symbol_bound
#print axioms NavierStokesFourierKatoPonce.kato_ponce_frequency_splitting

-- FourierSobolevCube.lean
#print axioms NavierStokesFourierSobolev.fourier_coeff_rapid_decay
#print axioms NavierStokesFourierSobolev.sobolev_to_smooth_series_summable

-- RicciFlowBarrier.lean
#print axioms NavierStokesRicciBarrier.classical_ricci_neck_shrinkage
#print axioms NavierStokesRicciBarrier.planck_ricci_curvature_bound
#print axioms NavierStokesRicciBarrier.perelman_F_functional_monotone
#print axioms NavierStokesRicciBarrier.perelman_navier_stokes_lyapunov_duality
#print axioms NavierStokesRicciBarrier.witness_ricci_perelman_barrier

-- Basic.lean
#print axioms NavierStokesUnifiedMathlib.witness_block1_dilaton_bounce
#print axioms NavierStokesUnifiedMathlib.witness_block2_two_phase_cascade
#print axioms NavierStokesUnifiedMathlib.consistency_witness_real

-- MainLinkage.lean
#print axioms NavierStokesMainLinkage.construct_unified_system_from_modules

-- BiotSavartSobolevBound.lean
#print axioms NavierStokesH2Budget.pointwise_h2_dissipation_bound
#print axioms NavierStokesH2Budget.derive_h2_budget_from_pde

-- EpsteinZeta3D.lean
#print axioms NavierStokesEpsteinZeta.summable_epsteinTerm

-- MasterTheoremV3_GeometricZeta.lean
#print axioms NavierStokesMasterV3.master_geometric_zeta_regularity

-- LocalGeometric.lean
#print axioms NavierStokesGeometricZeta.derived_agmon_linfty_bound
#print axioms NavierStokesGeometricZeta.local_conformal_dissipation_coercivity

-- Poincare3DFubini.lean
#print axioms NavierStokesPoincare3DFubini.poincare_3d_cube_from_fubini

-- Poincare1D.lean
#print axioms NavierStokesPoincare.cauchy_schwarz_interval
#print axioms NavierStokesPoincare.poincare_1d_interval
#print axioms NavierStokesPoincare.poincare_3d_cube_constant

-- Module4_EnstrophyBalance.lean
#print axioms NavierStokesSobolev3D.sobolev_embedding_H1_to_L6_3D
#print axioms NavierStokesSobolev3D.vorticity_in_L6_of_finite_dissipation

-- GalerkinExistence.lean
#print axioms NavierStokesGalerkinExistence.exists_local_galerkin_solution
#print axioms NavierStokesGalerkinExistence.global_nontrivial_viscous_witness

-- Koshi.lean
#print axioms NavierStokesConformalPDE.pointwise_enstrophy_density_deriv
#print axioms NavierStokesConformalPDE.derive_energy_balance_from_pde

-- div_curl_eq_zero.lean
#print axioms NavierStokesVectorCalculus.div_curl_eq_zero

#eval IO.println "🏁 АУДИТ ЗАВЕРШЁН. Проверьте, что каждая теорема выводит только [propext, Classical.choice, Quot.sound]"


## Аудит аксиом (Axiom Audit)

Все 40+ ключевых теорем проверены командой `#print axioms`.
Результат: каждая теорема зависит только от стандартных аксиом Lean 4:
`propext`, `Classical.choice`, `Quot.sound`.
Никаких `sorryAx` или пользовательских аксиом не используется.

Полный лог: [`axiom_audit_log.txt`](./axiom_audit_log.txt)
