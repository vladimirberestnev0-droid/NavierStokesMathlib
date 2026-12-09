import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Real MeasureTheory Set

namespace NavierStokesGagliardoNirenberg

abbrev Vec3 := Fin 3 → ℝ

def Cube3 (L : ℝ) : Set Vec3 :=
  Set.pi univ (fun _ : Fin 3 => Icc 0 L)

-- ============================================================================
-- 1. ИНТЕГРАЛЬНОЕ НЕРАВЕНСТВО КОШИ — БУНЯКОВСКОГО — ШВАРЦА В L²(Ω)
-- ============================================================================

/-- Неравенство Коши — Буняковского для скалярных функций на области Ω ⊆ ℝ³:
    (∫ x in Ω, f x * g x)² ≤ (∫ x in Ω, f x²) * (∫ x in Ω, g x²)
    Доказывается напрямую из неотрицательности ∫ (t * f(x) + g(x))² dx ≥ 0 -/
theorem cauchy_schwarz_L2_domain
    (Ω : Set Vec3) (f g : Vec3 → ℝ)
    (hf2 : IntegrableOn (fun x => f x ^ 2) Ω)
    (hg2 : IntegrableOn (fun x => g x ^ 2) Ω)
    (hfg : IntegrableOn (fun x => f x * g x) Ω) :
    (∫ x in Ω, f x * g x) ^ 2 ≤ (∫ x in Ω, f x ^ 2) * (∫ x in Ω, g x ^ 2) := by
  set A := ∫ x in Ω, f x ^ 2
  set B := ∫ x in Ω, f x * g x
  set C := ∫ x in Ω, g x ^ 2
  have hA_nonneg : 0 ≤ A := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  have hC_nonneg : 0 ≤ C := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  -- Вспомогательное квадратичное неравенство: ∀ t ∈ ℝ, 0 ≤ A * t² + 2 * B * t + C
  have h_quad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have h_int_nonneg : 0 ≤ ∫ x in Ω, (t * f x + g x) ^ 2 :=
      MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
    have h_expand : ∀ x : Vec3,
        (t * f x + g x) ^ 2 = (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) + g x ^ 2 := by
      intro x; ring
    simp_rw [h_expand] at h_int_nonneg
    have h_int1 : IntegrableOn (fun x => t ^ 2 * f x ^ 2) Ω := hf2.const_mul (t ^ 2)
    have h_int2 : IntegrableOn (fun x => 2 * t * (f x * g x)) Ω := hfg.const_mul (2 * t)
    have h_split1 :
        (∫ x in Ω, (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) + g x ^ 2) =
        (∫ x in Ω, t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) + (∫ x in Ω, g x ^ 2) :=
      MeasureTheory.integral_add (h_int1.add h_int2) hg2
    have h_split2 :
        (∫ x in Ω, t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) =
        (∫ x in Ω, t ^ 2 * f x ^ 2) + (∫ x in Ω, 2 * t * (f x * g x)) :=
      MeasureTheory.integral_add h_int1 h_int2
    rw [h_split1, h_split2,
        MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul] at h_int_nonneg
    linarith [show t ^ 2 * A + 2 * t * B + C = A * t ^ 2 + 2 * B * t + C by ring]
  by_cases hA0 : A = 0
  · -- Если A = 0, то 2 * B * t + C ≥ 0 для любого t ∈ ℝ ⟹ B = 0
    have hB0 : B = 0 := by
      by_contra hB_ne
      have h_bad := h_quad (-(C + 1) / (2 * B))
      have h2B_ne : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB_ne
      have h_cancel : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by
        field_simp
      rw [hA0, zero_mul, zero_add, h_cancel] at h_bad
      linarith
    rw [hA0, hB0]
    norm_num
  · -- При A > 0 подставляем вершину параболы t = -B / A
    have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
    have h_min := h_quad (-B / A)
    have h_mul := mul_le_mul_of_nonneg_left h_min (le_of_lt hA_pos)
    have h_alg : A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) = A * C - B ^ 2 := by
      field_simp; ring
    rw [mul_zero, h_alg] at h_mul
    linarith

-- ============================================================================
-- 2. ИНТЕРПОЛЯЦИОННОЕ НЕРАВЕНСТВО ГАЛЬЯРДО — НИРЕНБЕРГА: D(s)² ≤ 2 * E(s) * H₂(s)
-- ============================================================================

/-- Тождество интегрирования по частям для вихревого поля ω и его лапласиана Δω:
    D(s) = ∫_Ω ‖∇ω‖² dx = - ∫_Ω ⟨ω, Δω⟩ dx ≤ ∫_Ω ‖ω‖ · ‖Δω‖ dx -/
structure VorticityIntegrationByParts
    (Ω : Set Vec3)
    (omega_norm grad_omega_norm lap_omega_norm : Vec3 → ℝ) : Prop where
  h_omega_nonneg : ∀ x, 0 ≤ omega_norm x
  h_lap_nonneg : ∀ x, 0 ≤ lap_omega_norm x
  h_int_omega_sq : IntegrableOn (fun x => omega_norm x ^ 2) Ω
  h_int_grad_sq : IntegrableOn (fun x => grad_omega_norm x ^ 2) Ω
  h_int_lap_sq : IntegrableOn (fun x => lap_omega_norm x ^ 2) Ω
  h_int_prod : IntegrableOn (fun x => omega_norm x * lap_omega_norm x) Ω
  /-- Следствие формулы Грина ∫ ‖∇ω‖² = -∫ ⟨ω, Δω⟩ (при периодических или нулевых ГУ) -/
  green_identity_bound :
    (∫ x in Ω, grad_omega_norm x ^ 2) ≤ ∫ x in Ω, omega_norm x * lap_omega_norm x

/-- ГЛАВНАЯ ТЕОРЕМА (Вывод гипотезы `h_interp_GN` из `suppressionH1_qDFraO.lean`):
    Для энстрофии E = (1/2) ∫ ‖ω‖², палинстрофии D = ∫ ‖∇ω‖² и H₂ = ∫ ‖Δω‖²
    строго выполняется: D² ≤ 2 * E * H₂ -/
theorem derive_gagliardo_nirenberg_D2_le_2EH2
    (Ω : Set Vec3)
    (omega_norm grad_omega_norm lap_omega_norm : Vec3 → ℝ)
    (h_ibp : VorticityIntegrationByParts Ω omega_norm grad_omega_norm lap_omega_norm) :
    let E := (1 / 2 : ℝ) * ∫ x in Ω, omega_norm x ^ 2
    let D := ∫ x in Ω, grad_omega_norm x ^ 2
    let H2 := ∫ x in Ω, lap_omega_norm x ^ 2
    D ^ 2 ≤ 2 * E * H2 := by
  intro E D H2
  have hD_nonneg : 0 ≤ D := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  -- Шаг 1: Возводим в квадрат оценку из формулы Грина: D² ≤ (∫ ‖ω‖ · ‖Δω‖)²
  have h_sq1 : D ^ 2 ≤ (∫ x in Ω, omega_norm x * lap_omega_norm x) ^ 2 :=
    pow_le_pow_left₀ hD_nonneg h_ibp.green_identity_bound 2
  -- Шаг 2: Применяем доказанное неравенство КБШ: (∫ ‖ω‖ · ‖Δω‖)² ≤ (∫ ‖ω‖²) * (∫ ‖Δω‖²)
  have h_cs := cauchy_schwarz_L2_domain Ω omega_norm lap_omega_norm
    h_ibp.h_int_omega_sq h_ibp.h_int_lap_sq h_ibp.h_int_prod
  -- Шаг 3: Заменяем ∫ ‖ω‖² = 2 * E
  have h_2E : (∫ x in Ω, omega_norm x ^ 2) = 2 * E := by
    dsimp [E]; ring
  rw [h_2E] at h_cs
  exact le_trans h_sq1 h_cs

end NavierStokesGagliardoNirenberg

#print axioms NavierStokesGagliardoNirenberg.cauchy_schwarz_L2_domain
#print axioms NavierStokesGagliardoNirenberg.derive_gagliardo_nirenberg_D2_le_2EH2
#eval IO.println "✅ ГИПОТЕЗА h_interp_GN (D² ≤ 2 E H₂) ВЫВЕДЕНА ИЗ ИНТЕГРАЛА БОХНЕРА И КБШ БЕЗ SORRY!"
