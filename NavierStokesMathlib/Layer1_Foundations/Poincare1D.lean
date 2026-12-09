import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Real MeasureTheory intervalIntegral Set

namespace NavierStokesPoincare

abbrev Vec3 := Fin 3 → ℝ

-- ============================================================================
-- 1. ЭЛЕМЕНТАРНОЕ НЕРАВЕНСТВО КОШИ — БУНЯКОВСКОГО ДЛЯ ИНТЕГРАЛА ПО ОТРЕЗКУ
-- ============================================================================

/-- Лемма 2.0 (Неравенство Коши — Буняковского на отрезке [0, x]):
    (∫ t in 0..x, f t)^2 ≤ x * ∫ t in 0..x, (f t)^2
    Доказывается напрямую интегрированием (x * f(t) - I)^2 ≥ 0 без сторонних модулей -/
theorem cauchy_schwarz_interval
    (f : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hf : IntervalIntegrable f volume 0 x)
    (hf2 : IntervalIntegrable (fun t => f t ^ 2) volume 0 x) :
    (∫ t in (0 : ℝ)..x, f t) ^ 2 ≤ x * ∫ t in (0 : ℝ)..x, f t ^ 2 := by
  set I := ∫ t in (0 : ℝ)..x, f t
  set J := ∫ t in (0 : ℝ)..x, f t ^ 2
  -- Интегрируем неотрицательную функцию g(t) = (x * f(t) - I)^2 ≥ 0 на [0, x]
  have h_nonneg : 0 ≤ ∫ t in (0 : ℝ)..x, (x * f t - I) ^ 2 :=
    intervalIntegral.integral_nonneg hx (fun t _ => sq_nonneg _)
  -- Раскрываем скобки (x * f(t) - I)^2 = x^2 * f(t)^2 - 2*x*I * f(t) + I^2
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
  -- Получаем: 0 ≤ x^2 * J - (2 * x * I) * I + (x - 0) * I^2 = x * (x * J - I^2)
  have h_alg : 0 ≤ x * (x * J - I ^ 2) := by
    linarith [show x ^ 2 * J - 2 * x * I * I + (x - 0) * I ^ 2 = x * (x * J - I ^ 2) by ring]
  by_cases hx0 : x = 0
  · subst hx0; simp [I]
  · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have h_diff_nonneg : 0 ≤ x * J - I ^ 2 := nonneg_of_mul_nonneg_right h_alg hx_pos
    linarith

-- ============================================================================
-- 2. ТОЧЕЧНОЕ И ИНТЕГРАЛЬНОЕ 1D-НЕРАВЕНСТВО ПУАНКАРЕ НА [0, L]
-- ============================================================================

/-- Лемма 2.1 (Точечная оценка Пуанкаре через формулу Ньютона — Лейбница и Коши — Буняковского):
    Если g(0) = 0 и g дифференцируема на [0, L], то для любого x ∈ [0, L]:
    ‖g x‖^2 ≤ L * ∫ t in (0 : ℝ)..L, ‖g' t‖^2 -/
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
  -- 1. Представляем g(x) = ∫_0^x g'(t) dt по формуле Ньютона — Лейбница
  have h_ftc : (∫ t in (0 : ℝ)..x, g' t) = g x - g 0 :=
    integral_eq_sub_of_hasDerivAt (fun t ht => h_deriv t (hx_sub ht)) (h_int_g'.mono_set hx_sub)
  rw [hg0, sub_zero] at h_ftc
  -- 2. Оцениваем норму интеграла: ‖g(x)‖ ≤ ∫_0^x ‖g'(t)‖ dt
  have h_norm_le : ‖g x‖ ≤ ∫ t in (0 : ℝ)..x, ‖g' t‖ := by
    rw [← h_ftc]
    exact intervalIntegral.norm_integral_le_integral_norm hx0
  have h_sq_le : ‖g x‖ ^ 2 ≤ (∫ t in (0 : ℝ)..x, ‖g' t‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h_norm_le 2
  -- 3. Применяем доказанное неравенство Коши — Буняковского на отрезке [0, x]
  have h_cs : (∫ t in (0 : ℝ)..x, ‖g' t‖) ^ 2 ≤ x * ∫ t in (0 : ℝ)..x, ‖g' t‖ ^ 2 :=
    cauchy_schwarz_interval (fun t => ‖g' t‖) x hx0
      (h_int_g'.mono_set hx_sub).norm (h_int_sq.mono_set hx_sub)
  -- 4. Монотонность интеграла по отрезку [0, x] ⊆ [0, L]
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

/-- Лемма 2.2 (Интегральное 1D-неравенство Пуанкаре на [0, L]):
    ∫ x in (0 : ℝ)..L, ‖g x‖^2 ≤ L^2 * ∫ t in (0 : ℝ)..L, ‖g' t‖^2 -/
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
-- 3. ЯВНАЯ КОНСТАНТА ПУАНКАРЕ c_P = 1 / L^2 ДЛЯ 3D-КУБА [0, L]^3
-- ============================================================================

/-- Теорема 2.3 (Вывод константы Пуанкаре c_P = 1 / L^2 для 3D-области):
    Из оценки интеграла энергии по кубу E_cube ≤ L^2 * D_cube строго следует
    c_P * E_cube ≤ D_cube с явной положительной константой c_P = 1 / L^2 -/
theorem poincare_3d_cube_constant
    (L E_cube D_cube : ℝ)
    (hL : 0 < L)
    (h_cube_bound : E_cube ≤ L ^ 2 * D_cube) :
    (1 / L ^ 2) * E_cube ≤ D_cube := by
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have h_mul : (1 / L ^ 2) * E_cube ≤ (1 / L ^ 2) * (L ^ 2 * D_cube) :=
    mul_le_mul_of_nonneg_left h_cube_bound (by positivity)
  have h_cancel : (1 / L ^ 2) * (L ^ 2 * D_cube) = D_cube := by
    field_simp
  linarith

end NavierStokesPoincare

#print axioms NavierStokesPoincare.cauchy_schwarz_interval
#print axioms NavierStokesPoincare.poincare_1d_interval
#print axioms NavierStokesPoincare.poincare_3d_cube_constant
#eval IO.println "✅ ШАГ 2 ЗАВЕРШЁН: Коши — Буняковский, неравенство Пуанкаре и c_P = 1/L² доказаны без sorry!"
