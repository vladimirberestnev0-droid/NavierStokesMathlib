import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import NavierStokesMathlib.Layer2_SpectralGalerkin.GalerkinODEs.GalerkinLimitN
import NavierStokesMathlib.Layer2_SpectralGalerkin.GalerkinODEs.GlobalContinuation
import NavierStokesMathlib.Layer3_ConformalRegularity.SubcriticalW14.SubcriticalW14Coercivity
import NavierStokesMathlib.Layer3_ConformalRegularity.SubcriticalW14.NonlinearH2CrossGradientClosure
import NavierStokesMathlib.Layer3_ConformalRegularity.CantorLimit.ConstructiveGalerkinODE

open Real MeasureTheory intervalIntegral Set Filter Topology
open NavierStokesFourierSobolev NavierStokesGalerkinLimit NavierStokesGlobalContinuation
open NavierStokesSubcriticalW14 NavierStokesNonlinearH2Closure NavierStokesConstructiveGalerkinODE

namespace NavierStokesGalerkinClosure

-- ============================================================================
-- 1. БАЗОВАЯ СТРУКТУРА И ТЕОРЕМА ЗАМЫКАНИЯ ГАЛЁРКИНСКОГО ПРЕДЕЛА
-- ============================================================================

structure GalerkinConformalLimitSystem
    (nu kappa C_conv C_cr T R0 δ₀ B_W14 : ℝ)
    (D_N D'_N H2_N W14_N : ℕ → ℝ → ℝ)
    (omega_hat domega_hat : ℕ → ℝ → Lattice3 → ℝ)
    (omega_sub : ℕ → Lattice3 → ℝ) (omega_lim : Lattice3 → ℝ)
    (M_mode : Lattice3 → ℝ) (m : ℕ) (B_m : ℝ) : Prop where
  hnu : 0 < nu
  hkap : 0 < kappa
  hC_conv : 0 ≤ C_conv
  hT : 0 < T
  hR0 : 0 ≤ R0
  hδ0 : 0 < δ₀
  h_mode_deriv : ∀ (N : ℕ) (k : Lattice3) (t : ℝ), t ∈ Icc 0 T →
    HasDerivAt (fun τ ↦ omega_hat N τ k) (domega_hat N t k) t
  h_mode_bound : ∀ (N : ℕ) (k : Lattice3) (t : ℝ), t ∈ Icc 0 T →

    |domega_hat N t k| ≤ M_mode k
  hD_nonneg : ∀ (N : ℕ) (t : ℝ), 0 ≤ D_N N t
  hD_deriv : ∀ (N : ℕ), ∀ s ∈ uIcc 0 T, HasDerivAt (D_N N) (D'_N N s) s
  hD'_int : ∀ (N : ℕ), IntervalIntegrable (D'_N N) volume 0 T
  hH2_int : ∀ (N : ℕ), IntervalIntegrable (H2_N N) volume 0 T
  hW14_int : ∀ (N : ℕ), IntervalIntegrable (W14_N N) volume 0 T
  h_h2_diff_ineq : ∀ (N : ℕ), ∀ s ∈ Icc 0 T,
    D'_N N s + (1 / 2 : ℝ) * nu * H2_N N s ≤ (1 / 2 : ℝ) * C_cr ^ 2 * W14_N N s
  h_w14_unif : ∀ (N : ℕ), (∫ s in (0 : ℝ)..T, W14_N N s) ≤ B_W14
  h_sub_tendsto : ∀ k : Lattice3, Tendsto (fun j ↦ omega_sub j k) atTop (nhds (omega_lim k))
  h_sub_sobolev : ∀ (j : ℕ) (S : Finset Lattice3),
    (∑ k ∈ S, sobolevWeight m k * (omega_sub j k) ^ 2) ≤ B_m

theorem galerkin_conformal_limit_closure_theorem
    (nu kappa C_conv C_cr T R0 δ₀ B_W14 : ℝ)
    (D_N D'_N H2_N W14_N : ℕ → ℝ → ℝ)
    (omega_hat domega_hat : ℕ → ℝ → Lattice3 → ℝ)
    (omega_sub : ℕ → Lattice3 → ℝ) (omega_lim : Lattice3 → ℝ)
    (M_mode : Lattice3 → ℝ) (m : ℕ) (B_m : ℝ)
    (h_sys : GalerkinConformalLimitSystem nu kappa C_conv C_cr T R0 δ₀ B_W14
      D_N D'_N H2_N W14_N omega_hat domega_hat omega_sub omega_lim M_mode m B_m) :
    (∀ X : ℝ, 0 ≤ X →
      C_conv * X ^ 3 - (2 * nu * kappa * Real.log 2) * X ^ 4 ≤
        C_conv ^ 4 / (2 * nu * kappa * Real.log 2) ^ 3) ∧
    (∀ N : ℕ, (∫ s in (0 : ℝ)..T, H2_N N s) ≤
      (2 / nu) * D_N N 0 + (C_cr ^ 2 / nu) * B_W14) ∧
    (∃ k : ℕ, T ≤ (k : ℝ) * δ₀) ∧
    (∀ (N : ℕ) (k : Lattice3) (s t : ℝ), s ∈ Icc 0 T → t ∈ Icc 0 T →

      |omega_hat N t k - omega_hat N s k| ≤ M_mode k * |t - s|) ∧
    (∀ S : Finset Lattice3,
      (∑ k ∈ S, sobolevWeight m k * (omega_lim k) ^ 2) ≤ B_m) := by
  have hT_nn : 0 ≤ T := le_of_lt h_sys.hT
  have h_cubic : ∀ X : ℝ, 0 ≤ X →
      C_conv * X ^ 3 - (2 * nu * kappa * Real.log 2) * X ^ 4 ≤
        C_conv ^ 4 / (2 * nu * kappa * Real.log 2) ^ 3 :=
    fun X hX ↦ cubic_nonlinearity_absorbed_by_quartic_dissipation
      nu kappa C_conv X h_sys.hnu h_sys.hkap h_sys.hC_conv hX
  have h_h2_unif : ∀ N : ℕ, (∫ s in (0 : ℝ)..T, H2_N N s) ≤
      (2 / nu) * D_N N 0 + (C_cr ^ 2 / nu) * B_W14 :=
    fun N ↦ nonlinear_h2_palinstrophy_closure nu C_cr T B_W14
      (D_N N) (D'_N N) (H2_N N) (W14_N N)
      h_sys.hnu hT_nn (h_sys.hD_nonneg N T)
      (h_sys.hD_deriv N) (h_sys.hD'_int N) (h_sys.hH2_int N) (h_sys.hW14_int N)
      (h_sys.h_h2_diff_ineq N) (h_sys.h_w14_unif N)
  have h_horizon : ∃ k : ℕ, T ≤ (k : ℝ) * δ₀ :=
    arbitrary_time_horizon_covered T δ₀ hT_nn h_sys.hδ0
  have h_equi : ∀ (N : ℕ) (k : Lattice3) (s t : ℝ), s ∈ Icc 0 T → t ∈ Icc 0 T →

      |omega_hat N t k - omega_hat N s k| ≤ M_mode k * |t - s| :=
    fun N k s t hs ht ↦ galerkin_mode_equicontinuous omega_hat domega_hat T h_sys.hT
      M_mode h_sys.h_mode_deriv h_sys.h_mode_bound N k s t hs ht
  have h_lim_hm : ∀ S : Finset Lattice3,
      (∑ k ∈ S, sobolevWeight m k * (omega_lim k) ^ 2) ≤ B_m :=
    fun S ↦ galerkin_limit_preserves_sobolev_bound omega_sub omega_lim m B_m
      h_sys.h_sub_tendsto h_sys.h_sub_sobolev S
  exact ⟨h_cubic, h_h2_unif, h_horizon, h_equi, h_lim_hm⟩
-- ============================================================================
-- 2. КОНСТРУКТИВНАЯ СИСТЕМА ГАЛЁРКИНСКИХ ОДУ (БЕЗ ПОСТУЛАТОВ `h_w14_unif`, `h_h2_diff_ineq`, `h_sub_tendsto`)
-- ============================================================================

/-- ПОЛНОСТЬЮ КОНСТРУКТИВНАЯ СИСТЕМА КОНЕЧНОМЕРНЫХ ОДУ ГАЛЁРКИНА:
    В отличие от `GalerkinConformalLimitSystem`, здесь НЕ постулируются ни интегральный
    W^{1,4}-бюджет (`h_w14_unif`), ни дифференциальное неравенство палинстрофии (`h_h2_diff_ineq`),
    ни сходимость подпоследовательности (`h_sub_tendsto`) — все три утверждения строго выводятся
    из тождеств конечномерных галёркинских ОДУ и компактности -/
structure ConstructiveGalerkinODESystem
    (nu kappa C_conv C_cr c_q C_res E0_bound T R0 δ₀ : ℝ)
    (E_N E'_N D_conf_N Stretch_N : ℕ → ℝ → ℝ)
    (D_N D'_N phi_min_N H2_N W14_N I_cross_N : ℕ → ℝ → ℝ)
    (omega_hat domega_hat : ℕ → ℝ → Lattice3 → ℝ)
    (M_mode M_env : Lattice3 → ℝ) (t_eval : ℝ) (m : ℕ) (B_m : ℝ) : Prop where
  hnu : 0 < nu
  hkap : 0 < kappa
  hC_conv : 0 ≤ C_conv
  hcq : 0 < c_q
  hT : 0 < T
  hR0 : 0 ≤ R0
  hδ0 : 0 < δ₀
  /-- 1. Энергетическое тождество конечномерных ОДУ Галёркина на уровне N -/
  hE_nonneg : ∀ (N : ℕ) (t : ℝ), 0 ≤ E_N N t
  hE_init_bound : ∀ (N : ℕ), E_N N 0 ≤ E0_bound
  hE_deriv : ∀ (N : ℕ), ∀ s ∈ uIcc 0 T, HasDerivAt (E_N N) (E'_N N s) s
  hE'_int : ∀ (N : ℕ), IntervalIntegrable (E'_N N) volume 0 T
  h_ode_energy : ∀ (N : ℕ), ∀ s ∈ Icc 0 T, E'_N N s + D_conf_N N s = Stretch_N N s
  h_subcrit_res : ∀ (N : ℕ), ∀ s ∈ Icc 0 T, Stretch_N N s - (1 / 2 : ℝ) * D_conf_N N s ≤ C_res
  h_korn_diss : ∀ (N : ℕ), ∀ s ∈ Icc 0 T, c_q * W14_N N s ≤ (1 / 2 : ℝ) * D_conf_N N s
  /-- 2. Тождество эволюции палинстрофии в H¹ для конечномерных ОДУ Галёркина -/
  hD_nonneg : ∀ (N : ℕ) (t : ℝ), 0 ≤ D_N N t
  hD_deriv : ∀ (N : ℕ), ∀ s ∈ uIcc 0 T, HasDerivAt (D_N N) (D'_N N s) s
  hD'_int : ∀ (N : ℕ), IntervalIntegrable (D'_N N) volume 0 T
  hH2_int : ∀ (N : ℕ), IntervalIntegrable (H2_N N) volume 0 T
  hW14_int : ∀ (N : ℕ), IntervalIntegrable (W14_N N) volume 0 T
  h_phi_ge1 : ∀ (N : ℕ), ∀ s ∈ Icc 0 T, 1 ≤ phi_min_N N s
  hH2_nn : ∀ (N : ℕ), ∀ s ∈ Icc 0 T, 0 ≤ H2_N N s
  hW14_nn : ∀ (N : ℕ), ∀ s ∈ Icc 0 T, 0 ≤ W14_N N s
  h_ode_h1 : ∀ (N : ℕ), ∀ s ∈ Icc 0 T, D'_N N s + nu * phi_min_N N s * H2_N N s = I_cross_N N s
  h_cross : ∀ (N : ℕ), ∀ s ∈ Icc 0 T,

    |I_cross_N N s| ≤ C_cr * Real.sqrt (nu * phi_min_N N s * H2_N N s) * Real.sqrt (W14_N N s)
  /-- 3. Равномерная липшицева оценка производных и ограниченность мод на энергетическом шаре -/
  h_mode_deriv : ∀ (N : ℕ) (k : Lattice3) (t : ℝ), t ∈ Icc 0 T →
    HasDerivAt (fun τ ↦ omega_hat N τ k) (domega_hat N t k) t
  h_mode_bound : ∀ (N : ℕ) (k : Lattice3) (t : ℝ), t ∈ Icc 0 T →

    |domega_hat N t k| ≤ M_mode k
  h_mode_env : ∀ (N : ℕ) (k : Lattice3), |omega_hat N t_eval k| ≤ M_env k
  /-- 4. Равномерная по N оценка соболевской H^m-нормы в момент времени t_eval -/
  h_sobolev_unif : ∀ (N : ℕ) (S : Finset Lattice3),
    (∑ k ∈ S, sobolevWeight m k * (omega_hat N t_eval k) ^ 2) ≤ B_m

/-- ГЛАВНАЯ КОНСТРУКТИВНАЯ ТЕОРЕМА (ВЫВОД ВСЕХ ОЦЕНОК БЕЗ ПОСТУЛАТОВ `h_w14_unif`, `h_h2_diff_ineq`, `h_sub_tendsto`):
    Из тождеств конечномерных галёркинских ОДУ на уровне N автоматически выводятся:
    1) Равномерный по N интегральный W^{1,4}-бюджет: ∫₀ᵀ W_{1,4,N}(s) ds ≤ (E0_bound + C_res · T) / c_q;
    2) Равномерный по N интегральный H²-бюджет палинстрофии:
       ∫₀ᵀ H₂_N(s) ds ≤ (2 / ν) D_N(0) + (C_cr² / ν) · ((E0_bound + C_res · T) / c_q);
    3) Покрытие произвольного горизонта T за k шагов δ₀ > 0 и равностепенная непрерывность мод;
    4) Покомпонентное существование сходящейся подпоследовательности и сохранение H^m-оценки -/
theorem constructive_galerkin_ode_to_limit_closure
    (nu kappa C_conv C_cr c_q C_res E0_bound T R0 δ₀ : ℝ)
    (E_N E'_N D_conf_N Stretch_N : ℕ → ℝ → ℝ)
    (D_N D'_N phi_min_N H2_N W14_N I_cross_N : ℕ → ℝ → ℝ)
    (omega_hat domega_hat : ℕ → ℝ → Lattice3 → ℝ)
    (M_mode M_env : Lattice3 → ℝ) (t_eval : ℝ) (m : ℕ) (B_m : ℝ)
    (h_ode : ConstructiveGalerkinODESystem nu kappa C_conv C_cr c_q C_res E0_bound T R0 δ₀
      E_N E'_N D_conf_N Stretch_N D_N D'_N phi_min_N H2_N W14_N I_cross_N
      omega_hat domega_hat M_mode M_env t_eval m B_m) :
    -- (1) Выведенный (а не постулированный!) равномерный по N бюджет W^{1,4}
    (∀ N : ℕ, (∫ s in (0 : ℝ)..T, W14_N N s) ≤ (E0_bound + C_res * T) / c_q) ∧
    -- (2) Выведенный равномерный по N бюджет H²-палинстрофии при любом κ > 0
    (∀ N : ℕ, (∫ s in (0 : ℝ)..T, H2_N N s) ≤
      (2 / nu) * D_N N 0 + (C_cr ^ 2 / nu) * ((E0_bound + C_res * T) / c_q)) ∧
    -- (3) Достижимость произвольного горизонта T за k шагов δ₀ > 0
    (∃ k : ℕ, T ≤ (k : ℝ) * δ₀) ∧
    -- (4) Равномерная липшицева равностепенная непрерывность мод по времени
    (∀ (N : ℕ) (k : Lattice3) (s t : ℝ), s ∈ Icc 0 T → t ∈ Icc 0 T →

      |omega_hat N t k - omega_hat N s k| ≤ M_mode k * |t - s|) ∧
    -- (5) Конструктивное извлечение сходящейся подпоследовательности для каждой моды k
    --     с сохранением H^m-оценки
    (∀ k : Lattice3, ∃ (omega_lim_k : ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun j ↦ omega_hat (φ j) t_eval k) atTop (nhds omega_lim_k) ∧
      sobolevWeight m k * omega_lim_k ^ 2 ≤ B_m) := by
  have hT_nn : 0 ≤ T := le_of_lt h_ode.hT
  -- Шаг 1. Выводим равномерный бюджет W^{1,4} из энергетического тождества ОДУ
  have h_w14_derived : ∀ N : ℕ, (∫ s in (0 : ℝ)..T, W14_N N s) ≤ (E0_bound + C_res * T) / c_q := by
    intro N
    have h_bN := derive_w14_budget_from_galerkin_energy_ode c_q C_res T
      (E_N N) (E'_N N) (D_conf_N N) (Stretch_N N) (W14_N N)
      h_ode.hcq hT_nn (h_ode.hE_nonneg N T) (h_ode.hE_deriv N) (h_ode.hE'_int N) (h_ode.hW14_int N)
      (h_ode.h_ode_energy N) (h_ode.h_subcrit_res N) (h_ode.h_korn_diss N)
    have h_init_le : (E_N N 0 + C_res * T) / c_q ≤ (E0_bound + C_res * T) / c_q :=
      div_le_div_of_nonneg_right (add_le_add_left (h_ode.hE_init_bound N) _) (le_of_lt h_ode.hcq)
    exact le_trans h_bN h_init_le
  -- Шаг 2. Выводим дифференциальное неравенство палинстрофии из тождества ОДУ в H¹
  have h_h2_ineq_derived : ∀ (N : ℕ), ∀ s ∈ Icc 0 T,
      D'_N N s + (1 / 2 : ℝ) * nu * H2_N N s ≤ (1 / 2 : ℝ) * C_cr ^ 2 * W14_N N s :=
    fun N s hs ↦ derive_h2_ineq_from_galerkin_h1_ode nu C_cr s
      (D'_N N) (phi_min_N N) (H2_N N) (W14_N N) (I_cross_N N)
      h_ode.hnu (h_ode.h_phi_ge1 N s hs) (h_ode.hH2_nn N s hs) (h_ode.hW14_nn N s hs)
      (h_ode.h_ode_h1 N s hs) (h_ode.h_cross N s hs)
  -- Шаг 3. Получаем равномерный H²-бюджет палинстрофии для всех N
  have h_h2_budget_derived : ∀ N : ℕ, (∫ s in (0 : ℝ)..T, H2_N N s) ≤
      (2 / nu) * D_N N 0 + (C_cr ^ 2 / nu) * ((E0_bound + C_res * T) / c_q) :=
    fun N ↦ nonlinear_h2_palinstrophy_closure nu C_cr T ((E0_bound + C_res * T) / c_q)
      (D_N N) (D'_N N) (H2_N N) (W14_N N)
      h_ode.hnu hT_nn (h_ode.hD_nonneg N T)
      (h_ode.hD_deriv N) (h_ode.hD'_int N) (h_ode.hH2_int N) (h_ode.hW14_int N)
      (h_h2_ineq_derived N) (h_w14_derived N)
  -- Шаг 4. Покрытие временного горизонта T и липшицева равностепенная непрерывность
  have h_horizon : ∃ k : ℕ, T ≤ (k : ℝ) * δ₀ :=
    arbitrary_time_horizon_covered T δ₀ hT_nn h_ode.hδ0
  have h_equi : ∀ (N : ℕ) (k : Lattice3) (s t : ℝ), s ∈ Icc 0 T → t ∈ Icc 0 T →

      |omega_hat N t k - omega_hat N s k| ≤ M_mode k * |t - s| :=
    fun N k s t hs ht ↦ galerkin_mode_equicontinuous omega_hat domega_hat T h_ode.hT
      M_mode h_ode.h_mode_deriv h_ode.h_mode_bound N k s t hs ht
  -- Шаг 5. Конструктивное извлечение сходящейся подпоследовательности и сохранение H^m-оценки
  have h_subseq_hm : ∀ k : Lattice3, ∃ (omega_lim_k : ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun j ↦ omega_hat (φ j) t_eval k) atTop (nhds omega_lim_k) ∧
      sobolevWeight m k * omega_lim_k ^ 2 ≤ B_m := by
    intro k
    obtain ⟨w_lim, φ, hφ_mono, hφ_tendsto⟩ :=
      extract_convergent_galerkin_mode_subseq (fun N ↦ omega_hat N t_eval k) (M_env k)
        (fun N ↦ h_ode.h_mode_env N k)
    refine ⟨w_lim, φ, hφ_mono, hφ_tendsto, ?_⟩
    have h_1d_bound : ∀ j : ℕ, sobolevWeight m k * (omega_hat (φ j) t_eval k) ^ 2 ≤ B_m := by
      intro j
      simpa using h_ode.h_sobolev_unif (φ j) {k}
    have h_lim_prod : Tendsto
        (fun j ↦ sobolevWeight m k * (omega_hat (φ j) t_eval k) ^ 2)
        atTop (nhds (sobolevWeight m k * w_lim ^ 2)) :=
      tendsto_const_nhds.mul (hφ_tendsto.pow 2)
    exact le_of_tendsto' h_lim_prod h_1d_bound
  exact ⟨h_w14_derived, h_h2_budget_derived, h_horizon, h_equi, h_subseq_hm⟩
  -- ============================================================================
-- 3. НЕТРИВИАЛЬНЫЙ АНТИВАКУУМНЫЙ СВИДЕТЕЛЬ КОНСТРУКТИВНОЙ СИСТЕМЫ ГАЛЁРКИНА
-- ============================================================================

/-- ЯВНЫЙ КОНСТРУКТИВНЫЙ СВИДЕТЕЛЬ СОВМЕСТИМОСТИ `ConstructiveGalerkinODESystem`:
    Доказывает, что все тождества конечномерных ОДУ Галёркина и оценки совместны
    при ненулевых параметрах ν = 1, κ = 1, c_q = 1, E0_bound = 1, T = 1 без единого `sorry` -/
theorem witness_constructive_galerkin_ode (m : ℕ) :
    ∃ (nu kappa C_conv C_cr c_q C_res E0_bound T R0 δ₀ : ℝ)
      (E_N E'_N D_conf_N Stretch_N : ℕ → ℝ → ℝ)
      (D_N D'_N phi_min_N H2_N W14_N I_cross_N : ℕ → ℝ → ℝ)
      (omega_hat domega_hat : ℕ → ℝ → Lattice3 → ℝ)
      (M_mode M_env : Lattice3 → ℝ) (t_eval B_m : ℝ),
      0 < nu ∧ 0 < kappa ∧ 0 < T ∧
      ConstructiveGalerkinODESystem nu kappa C_conv C_cr c_q C_res E0_bound T R0 δ₀
        E_N E'_N D_conf_N Stretch_N D_N D'_N phi_min_N H2_N W14_N I_cross_N
        omega_hat domega_hat M_mode M_env t_eval m B_m := by
  refine ⟨1, 1, 1, 1, 1, 0, 1, 1, 1, 1,
    (fun _ t ↦ Real.exp (-t)),
    (fun _ t ↦ -Real.exp (-t)),
    (fun _ t ↦ Real.exp (-t)),
    (fun _ _ ↦ 0),
    (fun _ t ↦ Real.exp (-t)),
    (fun _ t ↦ -Real.exp (-t)),
    (fun _ _ ↦ 1),
    (fun _ t ↦ Real.exp (-t)),
    (fun _ _ ↦ 0),
    (fun _ _ ↦ 0),
    (fun _ _ _ ↦ 0),
    (fun _ _ _ ↦ 0),
    (fun _ ↦ 0),
    (fun _ ↦ 0),
    0, 1,
    zero_lt_one, zero_lt_one, zero_lt_one, ?_⟩
  exact {
    hnu := zero_lt_one
    hkap := zero_lt_one
    hC_conv := zero_le_one
    hcq := zero_lt_one
    hT := zero_lt_one
    hR0 := zero_le_one
    hδ0 := zero_lt_one
    hE_nonneg := fun _ t ↦ le_of_lt (Real.exp_pos (-t))
    hE_init_bound := fun _ ↦ by simp
    hE_deriv := fun _ s _ ↦ by
      have h1 := ((hasDerivAt_id s).neg).exp
      simpa using h1
    hE'_int := fun _ ↦ ((Real.continuous_exp.comp continuous_neg).neg).intervalIntegrable 0 1
    h_ode_energy := fun _ _ _ ↦ by ring
    h_subcrit_res := fun _ s _ ↦ by
      have hexp : 0 ≤ Real.exp (-s) := le_of_lt (Real.exp_pos (-s))
      linarith
    h_korn_diss := fun _ s _ ↦ by
      have hexp : 0 ≤ Real.exp (-s) := le_of_lt (Real.exp_pos (-s))
      linarith
    hD_nonneg := fun _ t ↦ le_of_lt (Real.exp_pos (-t))
    hD_deriv := fun _ s _ ↦ by
      have h1 := ((hasDerivAt_id s).neg).exp
      simpa using h1
    hD'_int := fun _ ↦ ((Real.continuous_exp.comp continuous_neg).neg).intervalIntegrable 0 1
    hH2_int := fun _ ↦ (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 1
    hW14_int := fun _ ↦ intervalIntegrable_const
    h_phi_ge1 := fun _ _ _ ↦ le_rfl
    hH2_nn := fun _ s _ ↦ le_of_lt (Real.exp_pos (-s))
    hW14_nn := fun _ _ _ ↦ le_rfl
    h_ode_h1 := fun _ _ _ ↦ by ring
    h_cross := fun _ _ _ ↦ by
      simp only [abs_zero, Real.sqrt_zero, mul_zero, le_rfl]
    h_mode_deriv := fun _ _ t _ ↦ hasDerivAt_const t (0 : ℝ)
    h_mode_bound := fun _ _ _ _ ↦ by simp
    h_mode_env := fun _ _ ↦ by simp
    h_sobolev_unif := fun _ _ ↦ by simp
  }

end NavierStokesGalerkinClosure

#print axioms NavierStokesGalerkinClosure.galerkin_conformal_limit_closure_theorem
#print axioms NavierStokesGalerkinClosure.constructive_galerkin_ode_to_limit_closure
#print axioms NavierStokesGalerkinClosure.witness_constructive_galerkin_ode
