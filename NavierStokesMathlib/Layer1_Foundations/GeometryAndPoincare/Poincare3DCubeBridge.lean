import NavierStokesMathlib.Layer1_Foundations.GeometryAndPoincare.Poincare1D
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Real MeasureTheory intervalIntegral Set

namespace NavierStokesPoincare3DBridge

abbrev Vec3 := Fin 3 → ℝ
abbrev CrossSection := ℝ × ℝ

-- ============================================================================
-- 1. 1D-НЕРАВЕНСТВО КОШИ — БУНЯКОВСКОГО И ПУАНКАРЕ НА ОТРЕЗКЕ [0, L]
-- ============================================================================

theorem cauchy_schwarz_interval
    (f : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hf : IntervalIntegrable f volume 0 x)
    (hf2 : IntervalIntegrable (fun t => f t ^ 2) volume 0 x) :
    (∫ t in (0 : ℝ)..x, f t) ^ 2 ≤ x * ∫ t in (0 : ℝ)..x, f t ^ 2 := by
  set I := ∫ t in (0 : ℝ)..x, f t
  set J := ∫ t in (0 : ℝ)..x, f t ^ 2
  have h_nonneg : 0 ≤ ∫ t in (0 : ℝ)..x, (x * f t - I) ^ 2 :=
    intervalIntegral.integral_nonneg hx (fun t _ => sq_nonneg _)
  have h_expand : ∀ t, (x * f t - I) ^ 2 = x ^ 2 * f t ^ 2 - (2 * x * I) * f t + I ^ 2 := by
    intro t; ring
  simp_rw [h_expand] at h_nonneg
  have h_int1 : IntervalIntegrable (fun t => x ^ 2 * f t ^ 2) volume 0 x := hf2.const_mul (x ^ 2)
  have h_int2 : IntervalIntegrable (fun t => (2 * x * I) * f t) volume 0 x := hf.const_mul (2 * x * I)
  rw [intervalIntegral.integral_add (h_int1.sub h_int2) intervalIntegrable_const,
      intervalIntegral.integral_sub h_int1 h_int2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,
      smul_eq_mul] at h_nonneg
  have h_alg : 0 ≤ x * (x * J - I ^ 2) := by
    linarith [show x ^ 2 * J - 2 * x * I * I + (x - 0) * I ^ 2 = x * (x * J - I ^ 2) by ring]
  by_cases hx0 : x = 0
  · subst hx0; simp [I]
  · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have h_diff_nonneg : 0 ≤ x * J - I ^ 2 := nonneg_of_mul_nonneg_right h_alg hx_pos
    linarith

theorem poincare_1d_pointwise
    (g g' : ℝ → Vec3) (L x : ℝ)
    (hL : 0 ≤ L) (hx0 : 0 ≤ x) (hxL : x ≤ L)
    (hg0 : g 0 = 0)
    (h_deriv : ∀ t ∈ uIcc 0 L, HasDerivAt g (g' t) t)
    (h_int_g' : IntervalIntegrable g' volume 0 L)
    (h_int_sq : IntervalIntegrable (fun t => ‖g' t‖ ^ 2) volume 0 L) :
    ‖g x‖ ^ 2 ≤ L * ∫ t in (0 : ℝ)..L, ‖g' t‖ ^ 2 := by
  have hx_sub : uIcc 0 x ⊆ uIcc 0 L := by
    rw [uIcc_of_le hx0, uIcc_of_le hL]
    exact Icc_subset_Icc_right hxL
  have h_ftc : (∫ t in (0 : ℝ)..x, g' t) = g x - g 0 :=
    integral_eq_sub_of_hasDerivAt (fun t ht => h_deriv t (hx_sub ht)) (h_int_g'.mono_set hx_sub)
  rw [hg0, sub_zero] at h_ftc
  have h_norm_le : ‖g x‖ ≤ ∫ t in (0 : ℝ)..x, ‖g' t‖ := by
    rw [← h_ftc]
    exact intervalIntegral.norm_integral_le_integral_norm hx0
  have h_sq_le : ‖g x‖ ^ 2 ≤ (∫ t in (0 : ℝ)..x, ‖g' t‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h_norm_le 2
  have h_cs : (∫ t in (0 : ℝ)..x, ‖g' t‖) ^ 2 ≤ x * ∫ t in (0 : ℝ)..x, ‖g' t‖ ^ 2 :=
    cauchy_schwarz_interval (fun t => ‖g' t‖) x hx0
      (h_int_g'.mono_set hx_sub).norm (h_int_sq.mono_set hx_sub)
  have h_mono_int : (∫ t in (0 : ℝ)..x, ‖g' t‖ ^ 2) ≤ ∫ t in (0 : ℝ)..L, ‖g' t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hx0, intervalIntegral.integral_of_le hL]
    exact MeasureTheory.setIntegral_mono_set h_int_sq.1
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall (fun _ h => Ioc_subset_Ioc_right hxL h))
  have h_int_x_nonneg : 0 ≤ ∫ t in (0 : ℝ)..x, ‖g' t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hx0 (fun _ _ => sq_nonneg _)
  have h_final_mul : x * (∫ t in (0 : ℝ)..x, ‖g' t‖ ^ 2) ≤ L * (∫ t in (0 : ℝ)..L, ‖g' t‖ ^ 2) :=
    mul_le_mul hxL h_mono_int h_int_x_nonneg hL
  linarith

theorem poincare_1d_interval
    (g g' : ℝ → Vec3) (L : ℝ)
    (hL : 0 ≤ L) (hg0 : g 0 = 0)
    (h_deriv : ∀ t ∈ uIcc 0 L, HasDerivAt g (g' t) t)
    (h_int_g : IntervalIntegrable (fun x => ‖g x‖ ^ 2) volume 0 L)
    (h_int_g' : IntervalIntegrable g' volume 0 L)
    (h_int_sq : IntervalIntegrable (fun t => ‖g' t‖ ^ 2) volume 0 L) :
    (∫ x in (0 : ℝ)..L, ‖g x‖ ^ 2) ≤ L ^ 2 * ∫ t in (0 : ℝ)..L, ‖g' t‖ ^ 2 := by
  let C := L * ∫ t in (0 : ℝ)..L, ‖g' t‖ ^ 2
  have h_pt : ∀ x ∈ Icc 0 L, ‖g x‖ ^ 2 ≤ C := by
    intro x hx
    exact poincare_1d_pointwise g g' L x hL hx.1 hx.2 hg0 h_deriv h_int_g' h_int_sq
  have h_int_le : (∫ x in (0 : ℝ)..L, ‖g x‖ ^ 2) ≤ ∫ _ in (0 : ℝ)..L, C :=
    intervalIntegral.integral_mono_on hL h_int_g intervalIntegrable_const h_pt
  rw [intervalIntegral.integral_const, smul_eq_mul] at h_int_le
  have h_eq : (L - 0) * C = L ^ 2 * ∫ t in (0 : ℝ)..L, ‖g' t‖ ^ 2 := by
    dsimp [C]
    ring
  linarith

-- ============================================================================
-- 2. СКВОЗНОЙ МОСТ: ОТ ГРАНИЧНОГО УСЛОВИЯ НА ГРАНИ x₀ = 0 К 3D-КУБУ [0, L]³
-- ============================================================================

lemma intervalIntegral_eq_restrict_Icc
    (f : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) :
    (∫ x in (0 : ℝ)..L, f x) = ∫ x : ℝ, f x ∂(volume.restrict (Icc 0 L)) := by
  rw [intervalIntegral.integral_of_le hL, MeasureTheory.restrict_Ioc_eq_restrict_Icc]

theorem poincare_3d_cube_from_dirichlet_face
    (L : ℝ) (hL : 0 < L)
    (ω_s d0_omega_s : ℝ × CrossSection → Vec3)
    (norm_grad_sq : ℝ × CrossSection → ℝ)
    (h_dirichlet_face : ∀ y : CrossSection, ω_s (0, y) = 0)
    (h_slice_deriv : ∀ (y : CrossSection) (x₀ : ℝ), x₀ ∈ uIcc 0 L →
      HasDerivAt (fun t => ω_s (t, y)) (d0_omega_s (x₀, y)) x₀)
    (h_partial_le_grad : ∀ p : ℝ × CrossSection, ‖d0_omega_s p‖ ^ 2 ≤ norm_grad_sq p)
    (h_int_omega : Integrable (fun p => ‖ω_s p‖ ^ 2)
      ((volume.restrict (Icc 0 L)).prod ((volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 L)))))
    (h_int_grad : Integrable norm_grad_sq
      ((volume.restrict (Icc 0 L)).prod ((volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 L)))))
    (h_slice_int_omega : ∀ y : CrossSection,
      IntervalIntegrable (fun x₀ => ‖ω_s (x₀, y)‖ ^ 2) volume 0 L)
    (h_slice_int_dω : ∀ y : CrossSection,
      IntervalIntegrable (fun x₀ => d0_omega_s (x₀, y)) volume 0 L)
    (h_slice_int_dω_sq : ∀ y : CrossSection,
      IntervalIntegrable (fun x₀ => ‖d0_omega_s (x₀, y)‖ ^ 2) volume 0 L)
    (h_slice_int_grad : ∀ y : CrossSection,
      IntervalIntegrable (fun x₀ => norm_grad_sq (x₀, y)) volume 0 L) :
    (1 / L ^ 2) * ((1 / 2 : ℝ) * ∫ p : ℝ × CrossSection, ‖ω_s p‖ ^ 2 ∂
      ((volume.restrict (Icc 0 L)).prod ((volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 L))))) ≤
    ∫ p : ℝ × CrossSection, norm_grad_sq p ∂
      ((volume.restrict (Icc 0 L)).prod ((volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 L)))) := by
  have hL_nonneg : 0 ≤ L := le_of_lt hL
  let μ_line : Measure ℝ := volume.restrict (Icc 0 L)
  let μ_plane : Measure CrossSection := (volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 L))
  have h_1d_slice : ∀ y : CrossSection,
      (∫ x₀ : ℝ, ‖ω_s (x₀, y)‖ ^ 2 ∂μ_line) ≤
      L ^ 2 * (∫ x₀ : ℝ, norm_grad_sq (x₀, y) ∂μ_line) := by
    intro y
    have h1 := poincare_1d_interval
      (fun x₀ => ω_s (x₀, y)) (fun x₀ => d0_omega_s (x₀, y)) L hL_nonneg
      (h_dirichlet_face y) (h_slice_deriv y)
      (h_slice_int_omega y) (h_slice_int_dω y) (h_slice_int_dω_sq y)
    have h2 : (∫ x₀ in (0 : ℝ)..L, ‖d0_omega_s (x₀, y)‖ ^ 2) ≤
              ∫ x₀ in (0 : ℝ)..L, norm_grad_sq (x₀, y) :=
      intervalIntegral.integral_mono_on hL_nonneg (h_slice_int_dω_sq y) (h_slice_int_grad y)
        (fun x₀ _ => h_partial_le_grad (x₀, y))
    have h3 : (∫ x₀ in (0 : ℝ)..L, ‖ω_s (x₀, y)‖ ^ 2) ≤
              L ^ 2 * ∫ x₀ in (0 : ℝ)..L, norm_grad_sq (x₀, y) := by
      have hL2_nonneg : 0 ≤ L ^ 2 := sq_nonneg L
      have hm := mul_le_mul_of_nonneg_left h2 hL2_nonneg
      linarith
    dsimp [μ_line]
    rw [← intervalIntegral_eq_restrict_Icc _ L hL_nonneg,
        ← intervalIntegral_eq_restrict_Icc _ L hL_nonneg]
    exact h3
  have h_fubini_omega :
      (∫ p : ℝ × CrossSection, ‖ω_s p‖ ^ 2 ∂(μ_line.prod μ_plane)) =
      ∫ y : CrossSection, (∫ x₀ : ℝ, ‖ω_s (x₀, y)‖ ^ 2 ∂μ_line) ∂μ_plane :=
    MeasureTheory.integral_prod_symm (fun p => ‖ω_s p‖ ^ 2) h_int_omega
  have h_fubini_grad :
      (∫ p : ℝ × CrossSection, norm_grad_sq p ∂(μ_line.prod μ_plane)) =
      ∫ y : CrossSection, (∫ x₀ : ℝ, norm_grad_sq (x₀, y) ∂μ_line) ∂μ_plane :=
    MeasureTheory.integral_prod_symm norm_grad_sq h_int_grad
  have h_plane_mono :
      (∫ y : CrossSection, (∫ x₀ : ℝ, ‖ω_s (x₀, y)‖ ^ 2 ∂μ_line) ∂μ_plane) ≤
      ∫ y : CrossSection, (L ^ 2 * ∫ x₀ : ℝ, norm_grad_sq (x₀, y) ∂μ_line) ∂μ_plane :=
    MeasureTheory.integral_mono
      h_int_omega.integral_prod_right
      (h_int_grad.integral_prod_right.const_mul (L ^ 2))
      h_1d_slice
  rw [MeasureTheory.integral_const_mul, ← h_fubini_omega, ← h_fubini_grad] at h_plane_mono
  have h_vol_nonneg : 0 ≤ ∫ p : ℝ × CrossSection, ‖ω_s p‖ ^ 2 ∂(μ_line.prod μ_plane) :=
    MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  have h_half_le :
      (1 / 2 : ℝ) * (∫ p : ℝ × CrossSection, ‖ω_s p‖ ^ 2 ∂(μ_line.prod μ_plane)) ≤
      L ^ 2 * (∫ p : ℝ × CrossSection, norm_grad_sq p ∂(μ_line.prod μ_plane)) := by
    linarith
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL
  have h_mul :
      (1 / L ^ 2) * ((1 / 2 : ℝ) * ∫ p : ℝ × CrossSection, ‖ω_s p‖ ^ 2 ∂(μ_line.prod μ_plane)) ≤
      (1 / L ^ 2) * (L ^ 2 * ∫ p : ℝ × CrossSection, norm_grad_sq p ∂(μ_line.prod μ_plane)) :=
    mul_le_mul_of_nonneg_left h_half_le (by positivity)
  have h_cancel :
      (1 / L ^ 2) * (L ^ 2 * ∫ p : ℝ × CrossSection, norm_grad_sq p ∂(μ_line.prod μ_plane)) =
      ∫ p : ℝ × CrossSection, norm_grad_sq p ∂(μ_line.prod μ_plane) := by
    field_simp
  linarith

end NavierStokesPoincare3DBridge

#print axioms NavierStokesPoincare3DBridge.poincare_3d_cube_from_dirichlet_face
#eval IO.println "✅ МОСТ 1 ЗАМКНУТ: 3D-неравенство Пуанкаре на кубе [0, L]³ выведено из 1D-оценки и Фубини без sorry!"
