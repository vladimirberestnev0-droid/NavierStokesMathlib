# Полный каталог верифицированных теорем и лемм (`NavierStokesMathlib`)

Все утверждения проверены компилятором **Lean 4** без использования `sorry` или пользовательских аксиом.

### 📄 `Layer1_Foundations/Cube3PoincareClosed.lean` (11)
* `cauchy_schwarz_subinterval`
* `poincare_1d_interior_zero`
* `cubeToProd_left_inv`
* `cubeToProd_right_inv`
* `mem_Cube3_iff`
* `measurable_cubeToProd`
* `measurable_prodToCube`
* `volume_preserving_cubeToProd`
* `intervalIntegral_eq_restrict_Icc`
* `integral_Cube3_eq_prod`
* `poincare_3d_Cube3_closed`

### 📄 `Layer1_Foundations/div_curl_eq_zero.lean` (4)
* `schwarz_partial_comm`
* `partialDeriv_sub`
* `partialVec_differentiable`
* `div_curl_eq_zero`

### 📄 `Layer1_Foundations/EpsteinZeta3D.lean` (8)
* `epsteinTerm_nonneg`
* `shellRadius_eq_zero_iff`
* `natAbs_cast_sq`
* `latticeNormSq_ge_shell_sq`
* `mem_latticeShell_iff`
* `card_latticeShell_le`
* `shell_sum_bound`
* `summable_epsteinTerm`

### 📄 `Layer1_Foundations/GagliardoNirenbergH2.lean` (2)
* `cauchy_schwarz_L2_domain`
* `derive_gagliardo_nirenberg_D2_le_2EH2`

### 📄 `Layer1_Foundations/Module4_EnstrophyBalance.lean` (3)
* `finrank_vec3`
* `sobolev_embedding_H1_to_L6_3D`
* `vorticity_in_L6_of_finite_dissipation`

### 📄 `Layer1_Foundations/Poincare1D.lean` (4)
* `cauchy_schwarz_interval`
* `poincare_1d_pointwise`
* `poincare_1d_interval`
* `poincare_3d_cube_constant`

### 📄 `Layer1_Foundations/Poincare3DCubeBridge.lean` (5)
* `cauchy_schwarz_interval`
* `poincare_1d_pointwise`
* `poincare_1d_interval`
* `intervalIntegral_eq_restrict_Icc`
* `poincare_3d_cube_from_dirichlet_face`

### 📄 `Layer1_Foundations/Poincare3DFubini.lean` (1)
* `poincare_3d_cube_from_fubini`

### 📄 `Layer2_SpectralGalerkin/FourierKatoPonce.lean` (4)
* `biot_savart_symbol_bound`
* `kNormSq_add_le`
* `add_pow_le_two_pow`
* `kato_ponce_frequency_splitting`

### 📄 `Layer2_SpectralGalerkin/FourierSobolevCube.lean` (5)
* `kNormSq_nonneg`
* `sobolevWeight_pos`
* `fourier_coeff_rapid_decay`
* `fourier_deriv_mode_dominated_by_epstein`
* `sobolev_to_smooth_series_summable`

### 📄 `Layer2_SpectralGalerkin/FourierSpatialSynthesis.lean` (4)
* `cosineMode_abs_le_one`
* `abs_fourier_summable_of_H2`
* `fourier_synthesis_uniformly_convergent`
* `synthesized_field_continuous_and_parseval`

### 📄 `Layer2_SpectralGalerkin/GalerkinExistence.lean` (2)
* `exists_local_galerkin_solution`
* `global_nontrivial_viscous_witness`

### 📄 `Layer2_SpectralGalerkin/GalerkinIntegralLimit.lean` (2)
* `galerkin_integral_equation_limit`
* `galerkin_limit_is_classical_pde_solution`

### 📄 `Layer2_SpectralGalerkin/GalerkinLimitN.lean` (3)
* `galerkin_mode_equicontinuous`
* `galerkin_limit_preserves_sobolev_bound`
* `galerkin_nonlinear_conv_bound`

### 📄 `Layer2_SpectralGalerkin/GlobalContinuation.lean` (2)
* `inductive_global_reachability`
* `arbitrary_time_horizon_covered`

### 📄 `Layer2_SpectralGalerkin/LerayProjectorConstructive.lean` (6)
* `partialDeriv_sub`
* `partialScalar_differentiable`
* `div_grad_eq_laplacian`
* `div_sub_grad_eq`
* `explicitLeray_projects_to_solenoidal`
* `explicitLeray_fixes_solenoidal`

### 📄 `Layer2_SpectralGalerkin/SpectralPoissonSolver.lean` (11)
* `laplaceEigenval_pos`
* `phaseLinearMap_apply`
* `phaseLinearMap_basis`
* `partialDeriv_fourierCosMode`
* `second_partialDeriv_fourierCosMode`
* `laplacian_fourierCosMode`
* `fourierCosMode_smooth`
* `laplacianScalar_linear_sum`
* `spectralPoissonSolver_smooth`
* `spectralPoissonSolver_solves_poisson`
* `spectralPoissonSolver_zero_on_solenoidal`

### 📄 `Layer3_ConformalRegularity/BiotSavartLogBridge.lean` (1)
* `derive_biot_savart_log_bound`

### 📄 `Layer3_ConformalRegularity/BiotSavartSobolevBound.lean` (2)
* `pointwise_h2_dissipation_bound`
* `derive_h2_budget_from_pde`

### 📄 `Layer3_ConformalRegularity/BKMRegularityBridge.lean` (2)
* `gronwall_integral_bound`
* `derive_bkm_criterion_from_gronwall`

### 📄 `Layer3_ConformalRegularity/BrezisGallouetLogBound.lean` (2)
* `log_cutoff_bound`
* `derive_calderon_zygmund_log_bound`

### 📄 `Layer3_ConformalRegularity/ContDiff.lean` (4)
* `enstrophy_nonneg`
* `conformal_dissipation_coercivity`
* `coupled_enstrophy_deriv_nonpos`
* `global_coupled_contDiff_smoothness`

### 📄 `Layer3_ConformalRegularity/GrandUnifiedNavierStokes.lean` (17)
* `enstrophyCube_nonneg`
* `palinstrophyCube_nonneg`
* `dilaton_bounce_continuum`
* `planck_coupling_satisfies_stabilization`
* `partialDeriv_sub`
* `partialScalar_differentiable`
* `div_sub_grad_eq`
* `explicitLeray_projects_to_solenoidal`
* `young_inequality_weighted`
* `sobolev_1d_Linf_bound`
* `grand_unified_planck_navier_stokes`
* `witnessLinear_smooth`
* `witnessLinear_norm_le`
* `witnessLinear_fderiv_norm_ge`
* `witnessLinear_poincare`
* `witnessLinear_bkm_crit`
* `exists_nontrivial_grand_unified_witness`

### 📄 `Layer3_ConformalRegularity/H1ToH2BudgetBridge.lean` (3)
* `nonlinear_absorption_from_conformal_H1`
* `derive_closed_h2_budget_from_conformal_H1`
* `witness_closed_h1_to_h2_budget`

### 📄 `Layer3_ConformalRegularity/Koshi.lean` (2)
* `pointwise_enstrophy_density_deriv`
* `derive_energy_balance_from_pde`

### 📄 `Layer3_ConformalRegularity/LocalGeometric.lean` (4)
* `epsteinTerm_nonneg`
* `epsteinZeta3D_nonneg`
* `derived_agmon_linfty_bound`
* `local_conformal_dissipation_coercivity`

### 📄 `Layer3_ConformalRegularity/MainLinkage.lean` (1)
* `construct_unified_system_from_modules`

### 📄 `Layer3_ConformalRegularity/MasterTheoremV3_GeometricZeta.lean` (6)
* `epsteinTerm_nonneg`
* `epsteinZeta3D_nonneg`
* `enstrophyCube_nonneg`
* `time_deriv_preserves_solenoidal`
* `local_conformal_dissipation_coercivity`
* `master_geometric_zeta_regularity`

### 📄 `Layer3_ConformalRegularity/suppressionH1.lean` (1)
* `derive_conformal_suppression_H1`

### 📄 `Layer4_RicciEinsteinPlanck/Basic.lean` (12)
* `no_caps_when_nonzero_flux`
* `dilaton_bounce_continuum`
* `darmois_israel_smooth_exit`
* `throat_geometry_implies_cascade_threshold`
* `bridge_blowup_to_regularity`
* `derive_quadratic_dissipation`
* `instantaneous_enstrophy_derivative_nonpos`
* `bochner_integral_enstrophy_bounded`
* `global_c_infinity_smoothness_mathlib`
* `consistency_witness_real`
* `witness_block1_dilaton_bounce`
* `witness_block2_two_phase_cascade`

### 📄 `Layer4_RicciEinsteinPlanck/DiscreteQuantumLaplacian.lean` (4)
* `discrete_laplacian_green_identity`
* `discrete_planck_laplacian_uv_cutoff`
* `discrete_leray_projects_and_idempotent`
* `witness_discrete_planck_laplacian`

### 📄 `Layer4_RicciEinsteinPlanck/EinsteinConformalBounce.lean` (8)
* `planckLengthSq_pos`
* `planckLength_pos`
* `einsteinCoupling_pos`
* `planckEnergyDensity_pos`
* `einstein_G00_nonneg`
* `einstein_gravitational_bounce_at_critical_density`
* `einstein_hubble_rate_bounded`
* `witness_einstein_conformal_bounce`

### 📄 `Layer4_RicciEinsteinPlanck/EinsteinNavierStokesBridge.lean` (4)
* `hydro_density_satisfies_einstein_bound`
* `toConformalEinsteinSystem`
* `unified_einstein_ricci_hydro_regularity`
* `witness_einstein_navier_stokes_bridge`

### 📄 `Layer4_RicciEinsteinPlanck/GrandSubPlanckianBridge.lean` (2)
* `grand_subplanckian_master_bridge`
* `witness_grand_subplanckian_bridge`

### 📄 `Layer4_RicciEinsteinPlanck/GravitationalWaveEchoUnitarity.lean` (3)
* `wronskian_scattering_unitarity`
* `gw_echo_power_spectrum_envelope`
* `witness_gw_echo_unitarity`

### 📄 `Layer4_RicciEinsteinPlanck/OneLoopEffectiveAction.lean` (4)
* `derive_conformal_factor_from_one_loop_action`
* `one_loop_matches_planck_bridge_and_activates`
* `one_loop_diffusive_coupling_stabilizes`
* `witness_one_loop_conformal_derivation`

### 📄 `Layer4_RicciEinsteinPlanck/PlanckPhysicalBridge.lean` (5)
* `conformalFactorSq_ge_one`
* `correspondence_classical_deviation_bound`
* `planck_coupling_satisfies_stabilization`
* `planck_vorticity_activates_barrier`
* `planck_bounce_bounds_enstrophy_density`

### 📄 `Layer4_RicciEinsteinPlanck/RicciFlowBarrier.lean` (5)
* `classical_ricci_neck_shrinkage`
* `planck_ricci_curvature_bound`
* `perelman_F_functional_monotone`
* `perelman_navier_stokes_lyapunov_duality`
* `witness_ricci_perelman_barrier`

### 📄 `Layer4_RicciEinsteinPlanck/sub_planckian_witness.lean` (4)
* `true_sub_planckian_tunneling`
* `sub_planckian_witness`
* `sub_planckian_hyperviscosity_trap`
* `sub_planckian_antiviscosity_inversion`

### 📄 `Layer4_RicciEinsteinPlanck/SubPlanckianThermodynamics.lean` (4)
* `hydro_entropy_decreases_in_antiviscosity`
* `generalized_second_law_subplanckian`
* `no_information_loss_unitary_bounce`
* `witness_subplanckian_thermodynamics`

---
## 📊 Сводная статистика библиотеки
* **Рабочих модулей (.lean):** 41
* **Верифицированных теорем и лемм:** 177
* **Всего строк:** 6928
* **Чистых строк кода:** 6047
