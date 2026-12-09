import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Real

namespace NavierStokesBrezisGallouet

-- ============================================================================
-- 1. МОНОТОННОСТЬ ЛОГАРИФМА И ОЦЕНКА ПОРОГА ОТСЕЧКИ R = 1 + H2 / (E + 1)
-- ============================================================================

lemma log_cutoff_bound
    (E H2 C_H2 : ℝ)
    (hE : 0 ≤ E) (hH2 : 0 ≤ H2) (hCH2 : 1 ≤ C_H2)
    (h_H2_poly : H2 ≤ C_H2 * (E + 1) ^ 2) :
    Real.log (1 + H2 / (E + 1)) ≤ Real.log 2 + 2 * Real.log (C_H2 * (E + 1)) := by
  have hE1_pos : 0 < E + 1 := by linarith
  set X : ℝ := C_H2 * (E + 1)
  have hX_ge1 : 1 ≤ X := by dsimp [X]; nlinarith
  have h_div_le : H2 / (E + 1) ≤ X := by
    rw [div_le_iff₀ hE1_pos]
    have h_eq : X * (E + 1) = C_H2 * (E + 1) ^ 2 := by dsimp [X]; ring
    linarith
  have h_1_le_X2 : 1 ≤ X ^ 2 := by nlinarith
  have h_X_le_X2 : X ≤ X ^ 2 := by nlinarith
  have h_arg_le : 1 + H2 / (E + 1) ≤ 2 * X ^ 2 := by linarith
  have h_arg_pos : 0 < 1 + H2 / (E + 1) := by positivity
  calc
    Real.log (1 + H2 / (E + 1))
      ≤ Real.log (2 * X ^ 2) := Real.log_le_log h_arg_pos h_arg_le
    _ = Real.log 2 + Real.log (X ^ 2) := Real.log_mul (by norm_num) (by positivity)
    _ = Real.log 2 + 2 * Real.log X := by
        rw [Real.log_pow]
        norm_num

-- ============================================================================
-- 2. ЧАСТОТНОЕ РАСЩЕПЛЕНИЕ ФУРЬЕ: НИЗКИЕ (|k| ≤ R) И ВЫСОКИЕ (|k| > R) МОДЫ
-- ============================================================================

/-- Структура спектрального разложения градиента скорости ‖∇u(s)‖_∞:
    1) Низкие частоты |k| ≤ R дают вклад ≤ C_low * E(s) * ln(1 + R)
    2) Высокие частоты |k| > R (хвост ряда Эпштейна ∑_{|k|>R} |k|⁻⁴ ~ 1/R)
       дают вклад ≤ C_high * √(H₂(s) / R) -/
structure FrequencySplitGradU
    (grad_u_linfty E H2 : ℝ → ℝ)
    (C_low C_high C_H2 : ℝ) : Prop where
  h_low_nonneg : 0 ≤ C_low
  h_high_nonneg : 0 ≤ C_high
  h_CH2_ge_one : 1 ≤ C_H2
  hE_nonneg : ∀ s : ℝ, 0 ≤ E s
  hH2_nonneg : ∀ s : ℝ, 0 ≤ H2 s
  /-- Полиномиальный контроль старшей H²-нормы через энстрофию -/
  h2_enstrophy_control : ∀ s : ℝ, H2 s ≤ C_H2 * (E s + 1) ^ 2
  /-- Оценка Брейзиса — Галлуэ при произвольном пороге отсечки R ≥ 1 -/
  spectral_split_bound : ∀ (s R : ℝ), 1 ≤ R →
    grad_u_linfty s ≤
      C_low * E s * Real.log (1 + R) + C_high * Real.sqrt (H2 s / R)

/-- ГЛАВНАЯ ТЕОРЕМА (Вывод `calderon_zygmund_log_bound` из расщепления спектра Фурье):
    Выбирая оптимальный порог отсечки R(s) = 1 + H₂(s) / (E(s) + 1) ≥ 1,
    строго выводим логарифмическую оценку Кальдерона — Зигмунда / Брейзиса — Галлуэ:
    ‖∇u(s)‖_∞ ≤ (2 * C_low) * (E(s) + 1) * ln(C_H2 * (E(s) + 1)) + (2 * C_low + C_high) * (E(s) + 1) -/
theorem derive_calderon_zygmund_log_bound
    (grad_u_linfty E H2 : ℝ → ℝ)
    (C_low C_high C_H2 : ℝ)
    (h_split : FrequencySplitGradU grad_u_linfty E H2 C_low C_high C_H2)
    (s : ℝ) :
    grad_u_linfty s ≤
      (2 * C_low) * (E s + 1) * Real.log (C_H2 * (E s + 1)) +
      (2 * C_low + C_high) * (E s + 1) := by
  have hE := h_split.hE_nonneg s
  have hH2 := h_split.hH2_nonneg s
  have hE1_pos : 0 < E s + 1 := by linarith
  -- Порог частотной отсечки: R = 1 + H₂(s) / (E(s) + 1) ≥ 1
  let R : ℝ := 1 + H2 s / (E s + 1)
  have hR_ge_one : 1 ≤ R := by
    dsimp [R]
    have : 0 ≤ H2 s / (E s + 1) := by positivity
    linarith
  have hR_pos : 0 < R := by linarith
  -- Шаг 1: Применяем спектральное разложение при R = 1 + H₂ / (E + 1)
  have h_base := h_split.spectral_split_bound s R hR_ge_one
  -- Шаг 2: Оцениваем высокочастотный хвост H₂ / R ≤ E + 1
  have h_tail_div : H2 s / R ≤ E s + 1 := by
    rw [div_le_iff₀ hR_pos]
    dsimp [R]
    have h_id : (E s + 1) * (1 + H2 s / (E s + 1)) = (E s + 1) + H2 s := by
      have h_ne : E s + 1 ≠ 0 := ne_of_gt hE1_pos
      field_simp

    linarith
  have h_sqrt_le : Real.sqrt (H2 s / R) ≤ E s + 1 := by
    have h_s1 : Real.sqrt (H2 s / R) ≤ Real.sqrt (E s + 1) := Real.sqrt_le_sqrt h_tail_div
    have h_ge1 : 1 ≤ E s + 1 := by linarith
    have h_s2 : Real.sqrt (E s + 1) ≤ E s + 1 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  -- Шаг 3: Оцениваем низкочастотный логарифм ln(1 + R) ≤ 2 + 2 * ln(C_H2 * (E + 1))
  have h_log2_le_1 : Real.log 2 ≤ 1 := by
    have h_2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h_l := Real.log_le_log (by norm_num) h_2_le_exp
    rwa [Real.log_exp] at h_l
  have h_log_R : Real.log (1 + R) ≤ 2 + 2 * Real.log (C_H2 * (E s + 1)) := by
    have h_R1 : 1 + R ≤ 2 * (1 + H2 s / (E s + 1)) := by dsimp [R]; linarith
    have h_arg_pos : 0 < 1 + R := by linarith
    have h_m1 : Real.log (1 + R) ≤ Real.log (2 * (1 + H2 s / (E s + 1))) :=
      Real.log_le_log h_arg_pos h_R1
    have h_m2 : Real.log (2 * (1 + H2 s / (E s + 1))) =
        Real.log 2 + Real.log (1 + H2 s / (E s + 1)) :=
      Real.log_mul (by norm_num) (by positivity)
    have h_lcb := log_cutoff_bound (E s) (H2 s) C_H2 hE hH2 h_split.h_CH2_ge_one
      (h_split.h2_enstrophy_control s)
    linarith
  have h_log_big_nonneg : 0 ≤ Real.log (C_H2 * (E s + 1)) :=
    Real.log_nonneg (by nlinarith [h_split.h_CH2_ge_one])
  have h_low_term :
      C_low * E s * Real.log (1 + R) ≤
      (2 * C_low) * (E s + 1) * Real.log (C_H2 * (E s + 1)) + (2 * C_low) * (E s + 1) := by
    have h1 : C_low * E s * Real.log (1 + R) ≤
        C_low * E s * (2 + 2 * Real.log (C_H2 * (E s + 1))) :=
      mul_le_mul_of_nonneg_left h_log_R (mul_nonneg h_split.h_low_nonneg hE)
    have h2 : C_low * E s * (2 + 2 * Real.log (C_H2 * (E s + 1))) ≤
        (2 * C_low) * (E s + 1) * Real.log (C_H2 * (E s + 1)) + (2 * C_low) * (E s + 1) := by
      nlinarith [h_split.h_low_nonneg]
    linarith
  have h_high_term : C_high * Real.sqrt (H2 s / R) ≤ C_high * (E s + 1) :=
    mul_le_mul_of_nonneg_left h_sqrt_le h_split.h_high_nonneg
  linarith [show (2 * C_low + C_high) * (E s + 1) =
                 (2 * C_low) * (E s + 1) + C_high * (E s + 1) by ring]

end NavierStokesBrezisGallouet

#print axioms NavierStokesBrezisGallouet.log_cutoff_bound
#print axioms NavierStokesBrezisGallouet.derive_calderon_zygmund_log_bound
#eval IO.println "✅ ЛОГАРИФМИЧЕСКАЯ ОЦЕНКА БРЕЙЗИСА — ГАЛЛУЭ / КАЛЬДЕРОНА — ЗИГМУНДА ВЫВЕДЕНА БЕЗ SORRY!"
