import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace NavierStokesLqcInflationWindow

-- ============================================================================
-- 1. ОТОБРАЖЕНИЕ ПЕРЕНОСА МАСШТАБА ОТ ОТСКОКА LQC ДО СОВРЕМЕННЫХ ДЕТЕКТОРОВ
-- ============================================================================

/-- Современная частота f_today(N_e) [Гц] космологического излома k_break = 0.0170 k_bounce
    как функция полного числа e-фолдингов N_e от квантового отскока до конца инфляции:
    f_today(N_e) = f_ref · exp(-(N_e - N_ref)) -/
noncomputable def presentBreakFrequency (f_ref N_ref N_e : ℝ) : ℝ :=
  f_ref * Real.exp (-(N_e - N_ref))

/-- ТЕОРЕМА 1 (Строгая монотонность частоты излома по длительности инфляции N_e):
    Если N_e1 < N_e2 и f_ref > 0, то f_today(N_e2) < f_today(N_e1).
    Это устанавливает взаимно однозначное соответствие между длительностью инфляции
    и частотным диапазоном (CMB → PTA/NANOGrav → LISA → ET). -/
theorem present_break_frequency_strictly_decreasing
    {f_ref N_ref N_e1 N_e2 : ℝ} (hf : 0 < f_ref) (hN : N_e1 < N_e2) :
    presentBreakFrequency f_ref N_ref N_e2 < presentBreakFrequency f_ref N_ref N_e1 := by
  unfold presentBreakFrequency
  apply mul_lt_mul_of_pos_left _ hf
  apply Real.exp_lt_exp.mpr
  linarith

/-- ТЕОРЕМА 2 (Точное окно детектора [f_min, f_max] и реконструкция числа e-фолдингов N_e):
    Для любой частотной полосы детектора [f_min, f_max] (0 < f_min ≤ f_max)
    излом k_break / k_bounce = 0.0170 попадает в полосу наблюдения тогда и только тогда,
    когда полное число e-фолдингов N_e лежит в точном интервале:
    N_ref - ln(f_max / f_ref) ≤ N_e ≤ N_ref - ln(f_min / f_ref).
    Наблюдение излома на частоте f_obs однозначно восстанавливает N_e = N_ref - ln(f_obs / f_ref). -/
theorem detector_band_efolds_window_iff
    {f_ref N_ref f_min f_max N_e : ℝ}
    (hf_ref : 0 < f_ref) (hf_min : 0 < f_min) (hf_max : 0 < f_max) :
    (f_min ≤ presentBreakFrequency f_ref N_ref N_e ∧
     presentBreakFrequency f_ref N_ref N_e ≤ f_max) ↔
    (N_ref - Real.log (f_max / f_ref) ≤ N_e ∧
     N_e ≤ N_ref - Real.log (f_min / f_ref)) := by
  unfold presentBreakFrequency
  have h_div_min : f_min ≤ f_ref * Real.exp (-(N_e - N_ref)) ↔
      f_min / f_ref ≤ Real.exp (-(N_e - N_ref)) := by
    rw [div_le_iff₀ hf_ref]
    ring_nf
  have h_div_max : f_ref * Real.exp (-(N_e - N_ref)) ≤ f_max ↔
      Real.exp (-(N_e - N_ref)) ≤ f_max / f_ref := by
    rw [le_div_iff₀ hf_ref]
    ring_nf
  rw [h_div_min, h_div_max]
  have h_log1 : f_min / f_ref ≤ Real.exp (-(N_e - N_ref)) ↔
      Real.log (f_min / f_ref) ≤ -(N_e - N_ref) := by
    rw [← Real.log_le_iff_le_exp (div_pos hf_min hf_ref)]
  have h_log2 : Real.exp (-(N_e - N_ref)) ≤ f_max / f_ref ↔
      -(N_e - N_ref) ≤ Real.log (f_max / f_ref) := by
    rw [← Real.le_log_iff_exp_le (div_pos hf_max hf_ref)]
  rw [h_log1, h_log2]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

-- ============================================================================
-- 2. АНТИВАКУУМНЫЙ СВИДЕТЕЛЬ ДЛЯ ОКНА ЧУВСТВИТЕЛЬНОСТИ LISA
-- ============================================================================

theorem witness_lisa_efolds_window :
    let f_ref : ℝ := 3 / 1000 -- 3 мГц (центр полосы LISA)
    let N_ref : ℝ := 645 / 10 -- 64.5 e-фолдингов
    presentBreakFrequency f_ref N_ref N_ref = 3 / 1000 := by
  unfold presentBreakFrequency
  simp

end NavierStokesLqcInflationWindow
