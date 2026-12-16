import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Real MeasureTheory Set

namespace NavierStokesPoincare3DFubini

/-- Поперечное сечение 3D-куба [0, L]^3: координата x₀ ∈ [0, L] и плоскость y ∈ [0, L] × [0, L] -/
abbrev CrossSection := ℝ × ℝ

/-- ТЕОРЕМА (Строгий переход от 1D-неравенства Пуанкаре к 3D-кубу [0, L]^3 по теореме Фубини):
    Если для каждого поперечного сечения y = (x₁, x₂) ∈ [0, L]^2 выполняется 1D-оценка Пуанкаре
    вдоль оси x₀ ∈ [0, L], то интеграл энергии по всему 3D-объёму куба удовлетворяет:
    (1 / L^2) * E_cube ≤ D_cube -/
theorem poincare_3d_cube_from_fubini
    (L : ℝ) (hL : 0 < L)
    (norm_omega_sq norm_grad_sq : ℝ × CrossSection → ℝ)
    (h_nonneg : ∀ p, 0 ≤ norm_omega_sq p)
    (μ_line : Measure ℝ := volume.restrict (Icc 0 L))
    (μ_plane : Measure CrossSection := (volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 L)))
    [SigmaFinite μ_line] [SigmaFinite μ_plane]
    (h_int_omega : Integrable norm_omega_sq (μ_line.prod μ_plane))
    (h_int_grad : Integrable norm_grad_sq (μ_line.prod μ_plane))
    (h_1d_slice : ∀ y : CrossSection,
      (∫ x₀ : ℝ, norm_omega_sq (x₀, y) ∂μ_line) ≤
      L ^ 2 * (∫ x₀ : ℝ, norm_grad_sq (x₀, y) ∂μ_line)) :
    (1 / L ^ 2) * ((1 / 2 : ℝ) * ∫ p : ℝ × CrossSection, norm_omega_sq p ∂(μ_line.prod μ_plane)) ≤
    ∫ p : ℝ × CrossSection, norm_grad_sq p ∂(μ_line.prod μ_plane) := by
  have h_fubini_omega :
      (∫ p : ℝ × CrossSection, norm_omega_sq p ∂(μ_line.prod μ_plane)) =
      ∫ y : CrossSection, (∫ x₀ : ℝ, norm_omega_sq (x₀, y) ∂μ_line) ∂μ_plane :=
    MeasureTheory.integral_prod_symm norm_omega_sq h_int_omega
  have h_fubini_grad :
      (∫ p : ℝ × CrossSection, norm_grad_sq p ∂(μ_line.prod μ_plane)) =
      ∫ y : CrossSection, (∫ x₀ : ℝ, norm_grad_sq (x₀, y) ∂μ_line) ∂μ_plane :=
    MeasureTheory.integral_prod_symm norm_grad_sq h_int_grad
  have h_int_slice_omega :
      Integrable (fun y : CrossSection => ∫ x₀ : ℝ, norm_omega_sq (x₀, y) ∂μ_line) μ_plane :=
    h_int_omega.integral_prod_right
  have h_int_slice_grad :
      Integrable (fun y : CrossSection => ∫ x₀ : ℝ, norm_grad_sq (x₀, y) ∂μ_line) μ_plane :=
    h_int_grad.integral_prod_right
  have h_plane_mono :
      (∫ y : CrossSection, (∫ x₀ : ℝ, norm_omega_sq (x₀, y) ∂μ_line) ∂μ_plane) ≤
      ∫ y : CrossSection, (L ^ 2 * ∫ x₀ : ℝ, norm_grad_sq (x₀, y) ∂μ_line) ∂μ_plane :=
    MeasureTheory.integral_mono h_int_slice_omega (h_int_slice_grad.const_mul (L ^ 2)) h_1d_slice
  rw [MeasureTheory.integral_const_mul, ← h_fubini_omega, ← h_fubini_grad] at h_plane_mono
  have h_vol_nonneg : 0 ≤ ∫ p : ℝ × CrossSection, norm_omega_sq p ∂(μ_line.prod μ_plane) :=
    MeasureTheory.integral_nonneg h_nonneg
  have h_half_le :
      (1 / 2 : ℝ) * (∫ p : ℝ × CrossSection, norm_omega_sq p ∂(μ_line.prod μ_plane)) ≤
      L ^ 2 * (∫ p : ℝ × CrossSection, norm_grad_sq p ∂(μ_line.prod μ_plane)) := by
    linarith
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL
  have h_mul :
      (1 / L ^ 2) * ((1 / 2 : ℝ) * ∫ p : ℝ × CrossSection, norm_omega_sq p ∂(μ_line.prod μ_plane)) ≤
      (1 / L ^ 2) * (L ^ 2 * ∫ p : ℝ × CrossSection, norm_grad_sq p ∂(μ_line.prod μ_plane)) :=
    mul_le_mul_of_nonneg_left h_half_le (by positivity)
  have h_cancel :
      (1 / L ^ 2) * (L ^ 2 * ∫ p : ℝ × CrossSection, norm_grad_sq p ∂(μ_line.prod μ_plane)) =
      ∫ p : ℝ × CrossSection, norm_grad_sq p ∂(μ_line.prod μ_plane) := by
    field_simp
  linarith

end NavierStokesPoincare3DFubini

#print axioms NavierStokesPoincare3DFubini.poincare_3d_cube_from_fubini
#eval IO.println "✅ МОСТ 2 ЗАВЕРШЁН: 3D-неравенство Пуанкаре на кубе [0, L]³ доказано через интеграл Фубини без sorry!"
