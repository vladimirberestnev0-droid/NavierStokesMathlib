import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import NavierStokesMathlib.Layer3_ConformalRegularity.ClosedPDE.SymmetricStrainDissipation
import NavierStokesMathlib.Layer3_ConformalRegularity.ClosedPDE.MasterTheoremV3_GeometricZeta

open Real MeasureTheory BigOperators
open NavierStokesSymmetricStrain NavierStokesMasterV3

namespace NavierStokesSubcriticalW14

-- ============================================================================
-- 1. ПОТОЧЕЧНАЯ КВАРТИЧНО-ЛОГАРИФМИЧЕСКАЯ КОЭРЦИТИВНОСТЬ (РЕЖИМ ЛИОНСА p = 4)
-- ============================================================================

/-- Локальная плотность конформно-планковской диссипации с учётом масштаба ω₀ > 0:
    D_loc = 2 ν (1 + κ ω_norm² ln(1 + ω_norm² / ω₀²)) ‖S(u)‖_F² -/
noncomputable def pointwiseLogStrainDissipation
    (nu kappa omega0 omega_norm : ℝ) (G : GradMatrix3) : ℝ :=
  let phi_sq := 1 + kappa * omega_norm ^ 2 * Real.log (1 + omega_norm ^ 2 / omega0 ^ 2)
  tensorDoubleDot (conformalViscousStressTensor nu phi_sq G) G

/-- ТЕОРЕМА 1 (Поточечное квартично-логарифмическое усиление в режиме сильных градиентов):
    При ν > 0, κ > 0, ω₀ > 0 в области развитой завихрённости |ω| ≥ ω₀
    конформный множитель строго превосходит 1 + κ (ln 2) |ω|², что даёт
    квартичную (p = 4) коэрцитивность по градиенту скорости:
    D_loc ≥ 2 ν ‖S‖_F² + (2 ν κ ln 2) · |ω|² · ‖S‖_F² -/
theorem pointwise_quartic_logarithmic_coercivity
    (nu kappa omega0 omega_norm : ℝ) (G : GradMatrix3)
    (hnu : 0 < nu) (hkap : 0 < kappa) (homega0 : 0 < omega0)
    (h_strong_vort : omega0 ≤ |omega_norm|) :
    2 * nu * frobeniusNormSq (strainTensor G) +
      (2 * nu * kappa * Real.log 2) * (omega_norm ^ 2 * frobeniusNormSq (strainTensor G)) ≤
      pointwiseLogStrainDissipation nu kappa omega0 omega_norm G := by
  unfold pointwiseLogStrainDissipation
  dsimp only
  have h_om_sq_ge : omega0 ^ 2 ≤ omega_norm ^ 2 := by
    have h1 : |omega0| ≤ |omega_norm| := by rwa [abs_of_pos homega0]
    exact sq_le_sq.mpr h1
  have h_ratio_ge1 : 1 ≤ omega_norm ^ 2 / omega0 ^ 2 :=
    (one_le_div (sq_pos_of_pos homega0)).mpr h_om_sq_ge
  have h_log_ge_ln2 : Real.log 2 ≤ Real.log (1 + omega_norm ^ 2 / omega0 ^ 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have h_s_nn : 0 ≤ frobeniusNormSq (strainTensor G) := by
    unfold frobeniusNormSq
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    exact sq_nonneg _
  have h_om_nn : 0 ≤ omega_norm ^ 2 := sq_nonneg _
  -- Используем точное тождество двойной свёртки из `SymmetricStrainDissipation.lean`
  have h_id : tensorDoubleDot (conformalViscousStressTensor nu
      (1 + kappa * omega_norm ^ 2 * Real.log (1 + omega_norm ^ 2 / omega0 ^ 2)) G) G =
      2 * nu * (1 + kappa * omega_norm ^ 2 * Real.log (1 + omega_norm ^ 2 / omega0 ^ 2)) *
      frobeniusNormSq (strainTensor G) := by
    unfold conformalViscousStressTensor tensorDoubleDot
    have h_strain_eq := strain_double_dot_grad_eq_norm_sq G
    unfold tensorDoubleDot at h_strain_eq
    calc ∑ i : Fin 3, ∑ j : Fin 3,
          (2 * nu * (1 + kappa * omega_norm ^ 2 * Real.log (1 + omega_norm ^ 2 / omega0 ^ 2)) *
            strainTensor G i j) * G i j
      _ = (2 * nu * (1 + kappa * omega_norm ^ 2 * Real.log (1 + omega_norm ^ 2 / omega0 ^ 2))) *
          (∑ i : Fin 3, ∑ j : Fin 3, strainTensor G i j * G i j) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          ring
      _ = 2 * nu * (1 + kappa * omega_norm ^ 2 * Real.log (1 + omega_norm ^ 2 / omega0 ^ 2)) *
          frobeniusNormSq (strainTensor G) := by
          rw [h_strain_eq]
  rw [h_id]
  have h_two : (0 : ℝ) < 2 := by norm_num
  have h_pref : 0 ≤ 2 * nu * kappa * (omega_norm ^ 2 * frobeniusNormSq (strainTensor G)) := by
    positivity
  have h_term_le :
      (2 * nu * kappa * Real.log 2) * (omega_norm ^ 2 * frobeniusNormSq (strainTensor G)) ≤
      (2 * nu * kappa * Real.log (1 + omega_norm ^ 2 / omega0 ^ 2)) *
      (omega_norm ^ 2 * frobeniusNormSq (strainTensor G)) := by
    nlinarith
  linarith

-- ============================================================================
-- 2. БЕЗУСЛОВНОЕ ПОГЛОЩЕНИЕ КУБИЧЕСКОЙ НЕЛИНЕЙНОСТИ ПРИ ЛЮБОМ κ > 0
-- ============================================================================

/-- ТЕОРЕМА 2 (Снятие жёсткого порога C_BS ≤ ν κ — субкритичность Лионса — Ладыженской):
    Для ЛЮБЫХ сколь угодно малых ν > 0, κ > 0 и ЛЮБОЙ константы нелинейного растяжения C_conv ≥ 0
    квартичная диссипация (2 ν κ ln 2) · X⁴ безусловно доминирует над кубическим ростом C_conv · X³
    вне явного компактного шара X ≤ C_conv / (2 ν κ ln 2), оставляя равномерно ограниченную
    сверху остаточную плотность производства:
    C_conv · X³ - (2 ν κ ln 2) · X⁴ ≤ C_conv⁴ / (2 ν κ ln 2)³ -/
theorem cubic_nonlinearity_absorbed_by_quartic_dissipation
    (nu kappa C_conv X : ℝ)
    (hnu : 0 < nu) (hkap : 0 < kappa) (hC : 0 ≤ C_conv) (hX : 0 ≤ X) :
    C_conv * X ^ 3 - (2 * nu * kappa * Real.log 2) * X ^ 4 ≤
      C_conv ^ 4 / (2 * nu * kappa * Real.log 2) ^ 3 := by
  set c4 := 2 * nu * kappa * Real.log 2
  have hc4_pos : 0 < c4 := by
    dsimp [c4]
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have htwo : (0 : ℝ) < 2 := by norm_num
    positivity
  by_cases h_large : C_conv ≤ c4 * X
  · have h_x3_nn : 0 ≤ X ^ 3 := pow_nonneg hX 3
    have h_dom : C_conv * X ^ 3 ≤ c4 * X ^ 4 := by
      calc C_conv * X ^ 3
        _ ≤ (c4 * X) * X ^ 3 := mul_le_mul_of_nonneg_right h_large h_x3_nn
        _ = c4 * X ^ 4 := by ring
    have h_rhs_nn : 0 ≤ C_conv ^ 4 / c4 ^ 3 := by positivity
    linarith
  · push Not at h_large
    have h_x_lt : X ≤ C_conv / c4 := (le_div_iff₀ hc4_pos).mpr (by linarith)
    have h_x3_le : X ^ 3 ≤ (C_conv / c4) ^ 3 := pow_le_pow_left₀ hX h_x_lt 3
    have h_c4x4_nn : 0 ≤ c4 * X ^ 4 := by positivity
    have h_bound : C_conv * X ^ 3 ≤ C_conv ^ 4 / c4 ^ 3 := by
      calc C_conv * X ^ 3
        _ ≤ C_conv * (C_conv / c4) ^ 3 := mul_le_mul_of_nonneg_left h_x3_le hC
        _ = C_conv ^ 4 / c4 ^ 3 := by ring
    linarith

-- ============================================================================
-- 3. ГЛОБАЛЬНАЯ ИНТЕГРАЛЬНАЯ КОЭРЦИТИВНОСТЬ В ПРОСТРАНСТВЕ W^{1,4}([0, L]^3)
-- ============================================================================

-- ============================================================================
-- 3. ГЛОБАЛЬНАЯ ИНТЕГРАЛЬНАЯ КОЭРЦИТИВНОСТЬ В ПРОСТРАНСТВЕ W^{1,4}([0, L]^3)
-- ============================================================================

/-- ТЕОРЕМА 3 (Априорный W^{1,4}-контроль градиента скорости через неравенство Корна):
    Если конформная диссипация интегрируема на кубе [0, L]^3 (∫_{[0,L]^3} D_loc dx ≤ B_diss)
    и выполняется L⁴-неравенство Корна (∫ ‖∇u‖_F⁴ dx ≤ C_Korn ∫ ‖S(u)‖_F⁴ dx)
    вместе с локальным соотношением завихрённости и сдвига (c_ω ‖S(u)‖_F² ≤ |ω|²),
    то L⁴-норма градиента скорости строго ограничена при ЛЮБОМ κ > 0 -/
theorem w14_korn_subcritical_energy_bound
    (L nu kappa C_Korn c_om B_diss : ℝ)
    (grad_norm4 strain_norm4 diss_density : Vec3 → ℝ)
    (hnu : 0 < nu) (hkap : 0 < kappa)
    (hCK : 0 < C_Korn) (hcom : 0 < c_om)
    (h_int_strain4 : IntegrableOn strain_norm4 (Cube3 L))
    (h_int_diss : IntegrableOn diss_density (Cube3 L))
    (h_korn_L4 : (∫ x in Cube3 L, grad_norm4 x) ≤ C_Korn * (∫ x in Cube3 L, strain_norm4 x))
    (h_pt_quartic : ∀ x ∈ Cube3 L,
      (2 * nu * kappa * Real.log 2 * c_om) * strain_norm4 x ≤ diss_density x)
    (h_diss_budget : (∫ x in Cube3 L, diss_density x) ≤ B_diss) :
    (∫ x in Cube3 L, grad_norm4 x) ≤
      (C_Korn / (2 * nu * kappa * Real.log 2 * c_om)) * B_diss := by
  set c_q := 2 * nu * kappa * Real.log 2 * c_om
  have hcq_pos : 0 < c_q := by
    dsimp [c_q]
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have htwo : (0 : ℝ) < 2 := by norm_num
    positivity
  have h_cube_meas : MeasurableSet (Cube3 L) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have h_int_mono :
      (∫ x in Cube3 L, c_q * strain_norm4 x) ≤ (∫ x in Cube3 L, diss_density x) :=
    MeasureTheory.setIntegral_mono_on (h_int_strain4.const_mul c_q) h_int_diss
      h_cube_meas (fun x hx => h_pt_quartic x hx)
  rw [MeasureTheory.integral_const_mul] at h_int_mono
  have h_strain4_le : (∫ x in Cube3 L, strain_norm4 x) ≤ B_diss / c_q :=
    (le_div_iff₀ hcq_pos).mpr (by linarith)
  calc (∫ x in Cube3 L, grad_norm4 x)
    _ ≤ C_Korn * (∫ x in Cube3 L, strain_norm4 x) := h_korn_L4
    _ ≤ C_Korn * (B_diss / c_q) := mul_le_mul_of_nonneg_left h_strain4_le (le_of_lt hCK)
    _ = (C_Korn / c_q) * B_diss := by ring

end NavierStokesSubcriticalW14

#print axioms NavierStokesSubcriticalW14.pointwise_quartic_logarithmic_coercivity
#print axioms NavierStokesSubcriticalW14.cubic_nonlinearity_absorbed_by_quartic_dissipation
#print axioms NavierStokesSubcriticalW14.w14_korn_subcritical_energy_bound
