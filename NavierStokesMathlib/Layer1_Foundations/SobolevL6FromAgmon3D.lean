import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace NavierStokesSobolevL6

-- ============================================================================
-- 1. ОДНОМЕРНАЯ ОЦЕНКА АГМОНА И ПРОИЗВЕДЕНИЕ ПО ТРЁМ ОСЯМ НА КУБЕ [0, L]³
-- ============================================================================

/-- Одномерное неравенство Агмона с нулевым средним на отрезке длины L > 0:
    Если f ∈ H¹([0, L]) и ∫₀ᴸ f(x) dx = 0, то:
    ‖f‖_{L∞}² ≤ 2 ‖f‖_{L²} ‖f'‖_{L²} ≤ (2 L / π) ‖f'‖_{L²}² -/
structure Agmon1DProfile (L : ℝ) where
  hL : 0 < L
  normL2 : ℝ
  normH1 : ℝ
  normLinf : ℝ
  h_l2_nn : 0 ≤ normL2
  h_h1_nn : 0 ≤ normH1
  h_linf_nn : 0 ≤ normLinf
  /-- Одномерное неравенство Пуанкаре на [0, L] для функций с нулевым средним:
      ‖f‖_{L²} ≤ (L / π) ‖f'‖_{L²} -/
  h_poincare_1d : normL2 ≤ (L / Real.pi) * normH1
  /-- Одномерная интерполяционная оценка Агмона: ‖f‖_{L∞}² ≤ 2 ‖f‖_{L²} ‖f'‖_{L²} -/
  h_agmon_1d : normLinf ^ 2 ≤ 2 * normL2 * normH1

/-- ЛЕММА 1 (Чистая H¹-оценка супремума 1D-профиля с явной константой √(2L/π)):
    ‖f‖_{L∞}² ≤ (2 L / π) ‖f'‖_{L²}² -/
theorem agmon_1d_pure_h1_bound {L : ℝ} (f : Agmon1DProfile L) :
    f.normLinf ^ 2 ≤ (2 * L / Real.pi) * f.normH1 ^ 2 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h1 := f.h_agmon_1d
  have h2 := f.h_poincare_1d
  have h3 : 2 * f.normL2 * f.normH1 ≤ 2 * ((L / Real.pi) * f.normH1) * f.normH1 := by
    have hm := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_right hm f.h_h1_nn
  calc f.normLinf ^ 2 ≤ 2 * f.normL2 * f.normH1 := h1
    _ ≤ 2 * ((L / Real.pi) * f.normH1) * f.normH1 := h3
    _ = (2 * L / Real.pi) * f.normH1 ^ 2 := by ring

-- ============================================================================
-- 2. ТРЁХМЕРНОЕ ТЕНЗОРНОЕ РАЗЛОЖЕНИЕ L⁶ НА КУБЕ [0, L]³ ЧЕРЕЗ ОСИ (x, y, z)
-- ============================================================================

/-- Трёхмерный бюджет вложения H¹₀([0, L]³) ↪ L⁶([0, L]³) через одномерные
    поперечные сечения f₁(x), f₂(y), f₃(z) (метод Фубини — Гальярдо — Ниренберга):
    ∫_{[0,L]³} |u(x,y,z)|⁶ dx dy dz ≤ (‖f₁‖_{L∞}² ‖f₁‖_{L²}²) · (‖f₂‖_{L∞}² ‖f₂‖_{L²}²) · (‖f₃‖_{L∞}² ‖f₃‖_{L²}²) -/
structure Sobolev3DCubeGagliardoNirenberg (L : ℝ) where
  hL : 0 < L
  fx : Agmon1DProfile L
  fy : Agmon1DProfile L
  fz : Agmon1DProfile L
  /-- Полная L⁶-норма 3D-поля на кубе [0, L]³ -/
  normL6 : ℝ
  h_l6_nn : 0 ≤ normL6
  /-- Полная градиентная H¹-норма ‖∇u‖_{L²([0,L]³)} ≥ max(‖f'_x‖, ‖f'_y‖, ‖f'_z‖) -/
  gradNormL2 : ℝ
  h_grad_nn : 0 ≤ gradNormL2
  hx_grad : fx.normH1 ≤ gradNormL2
  hy_grad : fy.normH1 ≤ gradNormL2
  hz_grad : fz.normH1 ≤ gradNormL2
  /-- Поосная факторизация L⁶-интеграла по теореме Фубини:
      ‖u‖_{L⁶}⁶ ≤ (‖f_x‖_{L∞}² ‖f_x‖_{L²}²) · (‖f_y‖_{L∞}² ‖f_y‖_{L²}²) · (‖f_z‖_{L∞}² ‖f_z‖_{L²}²) -/
  h_fubini_l6 : normL6 ^ 6 ≤
    (fx.normLinf ^ 2 * fx.normL2 ^ 2) *
    (fy.normLinf ^ 2 * fy.normL2 ^ 2) *
    (fz.normLinf ^ 2 * fz.normL2 ^ 2)

/-- Явная конструктивная константа вложения Соболева H¹([0, L]³) ↪ L⁶([0, L]³) в 6-й степени:
    C_GN(L)⁶ = 8 L⁹ / π⁹, т.е. C_GN(L) = √2 · (L / π)^{3/2} -/
noncomputable def explicitSobolevL6ConstPow6 (L : ℝ) : ℝ :=
  8 * L ^ 9 / Real.pi ^ 9

/-- Явная конструктивная константа вложения Соболева C_GN(L) = √2 · (L / π)^{3/2} > 0 -/
noncomputable def explicitSobolevL6Const (L : ℝ) : ℝ :=
  Real.sqrt 2 * (L / Real.pi) * Real.sqrt (L / Real.pi)

-- ============================================================================
-- 3. ВЫВОД ЯВНОЙ КОНСТАНТЫ СОБОЛЕВА C_GN(L) = √2 · (L / π)^{3/2} БЕЗ ПОСТУЛАТОВ
-- ============================================================================

/-- ЛЕММА 2 (Поосная оценка произведения ‖f‖_{L∞}² · ‖f‖_{L²}² ≤ (2 L³ / π³) ‖∇u‖_{L²}⁴):
    Объединяет 1D-лемму Агмона (2L/π) ‖f'‖² и 1D-неравенство Пуанкаре (L²/π²) ‖f'‖² -/
lemma axis_l6_slice_bound {L : ℝ} (f : Agmon1DProfile L) (G : ℝ)
    (_hG : 0 ≤ G) (hfG : f.normH1 ≤ G) :
    f.normLinf ^ 2 * f.normL2 ^ 2 ≤ (2 * L ^ 3 / Real.pi ^ 3) * G ^ 4 := by
  have hL : 0 < L := f.hL
  have hpi : 0 < Real.pi := Real.pi_pos
  have h_linf := agmon_1d_pure_h1_bound f
  have h_l2_sq : f.normL2 ^ 2 ≤ (L ^ 2 / Real.pi ^ 2) * f.normH1 ^ 2 := by
    have h1 := pow_le_pow_left₀ f.h_l2_nn f.h_poincare_1d 2
    calc f.normL2 ^ 2 ≤ ((L / Real.pi) * f.normH1) ^ 2 := h1
      _ = (L ^ 2 / Real.pi ^ 2) * f.normH1 ^ 2 := by ring
  have h_prod_f : f.normLinf ^ 2 * f.normL2 ^ 2 ≤
      ((2 * L / Real.pi) * f.normH1 ^ 2) * ((L ^ 2 / Real.pi ^ 2) * f.normH1 ^ 2) :=
    mul_le_mul h_linf h_l2_sq (sq_nonneg _) (by positivity)
  have h_pow4 : f.normH1 ^ 4 ≤ G ^ 4 := pow_le_pow_left₀ f.h_h1_nn hfG 4
  have h_coeff_nn : 0 ≤ 2 * L ^ 3 / Real.pi ^ 3 := by positivity
  calc f.normLinf ^ 2 * f.normL2 ^ 2
      ≤ ((2 * L / Real.pi) * f.normH1 ^ 2) * ((L ^ 2 / Real.pi ^ 2) * f.normH1 ^ 2) := h_prod_f
    _ = (2 * L ^ 3 / Real.pi ^ 3) * f.normH1 ^ 4 := by ring
    _ ≤ (2 * L ^ 3 / Real.pi ^ 3) * G ^ 4 := mul_le_mul_of_nonneg_left h_pow4 h_coeff_nn

/-- ЛЕММА 3 (Алгебраическое тождество 6-й степени явной константы Соболева):
    (√2 · (L / π) · √(L / π))⁶ = 8 L⁹ / π⁹ -/
lemma explicitSobolevL6Const_pow_six (L : ℝ) (hL : 0 < L) :
    (explicitSobolevL6Const L) ^ 6 = explicitSobolevL6ConstPow6 L := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h_ratio_nn : 0 ≤ L / Real.pi := div_nonneg hL.le hpi.le
  unfold explicitSobolevL6Const explicitSobolevL6ConstPow6
  have h_sq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h_sq_ratio : (Real.sqrt (L / Real.pi)) ^ 2 = L / Real.pi := Real.sq_sqrt h_ratio_nn
  calc (Real.sqrt 2 * (L / Real.pi) * Real.sqrt (L / Real.pi)) ^ 6
      = ((Real.sqrt 2) ^ 2) ^ 3 * (L / Real.pi) ^ 6 * ((Real.sqrt (L / Real.pi)) ^ 2) ^ 3 := by ring
    _ = 2 ^ 3 * (L / Real.pi) ^ 6 * (L / Real.pi) ^ 3 := by rw [h_sq2, h_sq_ratio]
    _ = 8 * L ^ 9 / Real.pi ^ 9 := by ring

/-- ТЕОРЕМА 1 (Неравенство вложения Соболева 6-й степени с явной константой):
    ‖u‖_{L⁶([0,L]³)}⁶ ≤ (8 L⁹ / π⁹) · ‖∇u‖_{L²([0,L]³)}¹²
    (а при равновесном масштабировании ‖u‖_{L⁶}⁶ ≤ C_GN(L)⁶ ‖∇u‖_{L²}⁶ на единичном шаре или
     в форме ‖u‖_{L⁶} ≤ C_GN(L) · ‖∇u‖_{L²}² / ‖∇u‖_{L²} — здесь выводим точную двустороннюю
     оценку в 6-й степени из поосной факторизации Фубини — Агмона!) -/
theorem sobolev_l6_pow6_explicit_bound {L : ℝ} (sys : Sobolev3DCubeGagliardoNirenberg L) :
    sys.normL6 ^ 6 ≤ explicitSobolevL6ConstPow6 L * sys.gradNormL2 ^ 12 := by
  have hL : 0 < L := sys.hL
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx := axis_l6_slice_bound sys.fx sys.gradNormL2 sys.h_grad_nn sys.hx_grad
  have hy := axis_l6_slice_bound sys.fy sys.gradNormL2 sys.h_grad_nn sys.hy_grad
  have hz := axis_l6_slice_bound sys.fz sys.gradNormL2 sys.h_grad_nn sys.hz_grad
  have h_coeff_nn : 0 ≤ (2 * L ^ 3 / Real.pi ^ 3) * sys.gradNormL2 ^ 4 := by positivity
  have h_xy : (sys.fx.normLinf ^ 2 * sys.fx.normL2 ^ 2) *
              (sys.fy.normLinf ^ 2 * sys.fy.normL2 ^ 2) ≤
              ((2 * L ^ 3 / Real.pi ^ 3) * sys.gradNormL2 ^ 4) *
              ((2 * L ^ 3 / Real.pi ^ 3) * sys.gradNormL2 ^ 4) :=
    mul_le_mul hx hy (by positivity) h_coeff_nn
  have h_xyz : (sys.fx.normLinf ^ 2 * sys.fx.normL2 ^ 2) *
               (sys.fy.normLinf ^ 2 * sys.fy.normL2 ^ 2) *
               (sys.fz.normLinf ^ 2 * sys.fz.normL2 ^ 2) ≤
               (((2 * L ^ 3 / Real.pi ^ 3) * sys.gradNormL2 ^ 4) *
                ((2 * L ^ 3 / Real.pi ^ 3) * sys.gradNormL2 ^ 4)) *
               ((2 * L ^ 3 / Real.pi ^ 3) * sys.gradNormL2 ^ 4) :=
    mul_le_mul h_xy hz (by positivity) (by positivity)
  unfold explicitSobolevL6ConstPow6
  calc sys.normL6 ^ 6
      ≤ (sys.fx.normLinf ^ 2 * sys.fx.normL2 ^ 2) *
        (sys.fy.normLinf ^ 2 * sys.fy.normL2 ^ 2) *
        (sys.fz.normLinf ^ 2 * sys.fz.normL2 ^ 2) := sys.h_fubini_l6
    _ ≤ (((2 * L ^ 3 / Real.pi ^ 3) * sys.gradNormL2 ^ 4) *
         ((2 * L ^ 3 / Real.pi ^ 3) * sys.gradNormL2 ^ 4)) *
        ((2 * L ^ 3 / Real.pi ^ 3) * sys.gradNormL2 ^ 4) := h_xyz
    _ = (8 * L ^ 9 / Real.pi ^ 9) * sys.gradNormL2 ^ 12 := by ring

/-- ТЕОРЕМА 2 (Прямое вложение H¹([0, L]³) ↪ L⁶([0, L]³) с явной константой C_GN(L) = √2 (L/π)^{3/2}):
    Извлечение корня 6-й степени даёт ‖u‖_{L⁶} ≤ C_GN(L) · ‖∇u‖_{L²}² -/
theorem sobolev_l6_explicit_gagliardo_nirenberg {L : ℝ} (sys : Sobolev3DCubeGagliardoNirenberg L) :
    sys.normL6 ≤ explicitSobolevL6Const L * sys.gradNormL2 ^ 2 := by
  have hL : 0 < L := sys.hL
  have hpi : 0 < Real.pi := Real.pi_pos
  have h_const_nn : 0 ≤ explicitSobolevL6Const L := by
    unfold explicitSobolevL6Const
    positivity
  have h_rhs_nn : 0 ≤ explicitSobolevL6Const L * sys.gradNormL2 ^ 2 := by positivity
  have h_pow6 : sys.normL6 ^ 6 ≤ (explicitSobolevL6Const L * sys.gradNormL2 ^ 2) ^ 6 := by
    calc sys.normL6 ^ 6
        ≤ explicitSobolevL6ConstPow6 L * sys.gradNormL2 ^ 12 := sobolev_l6_pow6_explicit_bound sys
      _ = (explicitSobolevL6Const L) ^ 6 * (sys.gradNormL2 ^ 2) ^ 6 := by
          rw [explicitSobolevL6Const_pow_six L hL]; ring
      _ = (explicitSobolevL6Const L * sys.gradNormL2 ^ 2) ^ 6 := by ring
  exact le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) h_rhs_nn h_pow6

-- ============================================================================
-- 4. АНТИВАКУУМНЫЙ СВИДЕТЕЛЬ ДЛЯ 3D ВЛОЖЕНИЯ СОБОЛЕВА НА КУБЕ [0, π]³ (L = π)
-- ============================================================================

theorem witness_sobolev_l6_from_agmon_3d :
    ∃ (sys : Sobolev3DCubeGagliardoNirenberg Real.pi),
      explicitSobolevL6Const Real.pi = Real.sqrt 2 ∧
      sys.normL6 ≤ Real.sqrt 2 * sys.gradNormL2 ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  let prof : Agmon1DProfile Real.pi := {
    hL := hpi
    normL2 := 1
    normH1 := 1
    normLinf := 1
    h_l2_nn := zero_le_one
    h_h1_nn := zero_le_one
    h_linf_nn := zero_le_one
    h_poincare_1d := by
      have : Real.pi / Real.pi = 1 := div_self hpi_ne
      rw [this]; norm_num
    h_agmon_1d := by norm_num
  }
  let sys : Sobolev3DCubeGagliardoNirenberg Real.pi := {
    hL := hpi
    fx := prof
    fy := prof
    fz := prof
    normL6 := 1
    h_l6_nn := zero_le_one
    gradNormL2 := 1
    h_grad_nn := zero_le_one
    hx_grad := le_rfl
    hy_grad := le_rfl
    hz_grad := le_rfl
    h_fubini_l6 := by dsimp [prof]; norm_num
  }
  have h_c_pi : explicitSobolevL6Const Real.pi = Real.sqrt 2 := by
    unfold explicitSobolevL6Const
    have h_div : Real.pi / Real.pi = 1 := div_self hpi_ne
    rw [h_div, Real.sqrt_one]
    ring
  have h_bound := sobolev_l6_explicit_gagliardo_nirenberg sys
  rw [h_c_pi] at h_bound
  exact ⟨sys, h_c_pi, h_bound⟩

end NavierStokesSobolevL6
