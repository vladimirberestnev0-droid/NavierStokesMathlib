import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace NavierStokesHorizonBarrier

-- ============================================================================
-- 1. МЕХАНИЗМ ОТРАЖЕНИЯ R₀ > 0: КОНФОРМНАЯ ИНВАРИАНТНОСТЬ VS. НАРУШЕНИЕ НА ОТСКОКЕ
-- ============================================================================

/-- Эффективный потенциал рассеяния тензорных мод Муханова — Сасаки на растянутом
    горизонте (r - r_+ ~ ℓ_P), складывающийся из вклада голономного отскока LQC
    и однопетлевой конформной аномалии следа ⟨T^μ_μ⟩ ≠ 0:
    V_eff = V_LQC + V_anom ≥ 0 -/
structure StretchedHorizonPotential where
  V_LQC : ℝ
  V_anom : ℝ
  h_lqc_nn : 0 ≤ V_LQC
  h_anom_nn : 0 ≤ V_anom

def totalBarrierPotential (pot : StretchedHorizonPotential) : ℝ :=
  pot.V_LQC + pot.V_anom

/-- Базовый коэффициент отражения R₀(k, V_eff) на потенциальном барьере
    растянутого горизонта (борновско-потенциальная модель барьера ширины ~ ℓ_P):
    R₀(k, V_eff) = V_eff / (V_eff + 4 k²) -/
noncomputable def horizonBarrierBaseReflectivity (k : ℝ) (pot : StretchedHorizonPotential) : ℝ :=
  totalBarrierPotential pot / (totalBarrierPotential pot + 4 * k ^ 2)

/-- ТЕОРЕМА 1 (Нулевое отражение при сохранении точной конформной инвариантности):
    Если квантовый отскок и конформная аномалия отсутствуют (V_LQC = 0, V_anom = 0),
    то в силу конформной инвариантности смешанного 4D тензора Вейля нулевые геодезические
    проходят без отражения: R₀ = 0 (отсутствие эха в классической ОТО) -/
theorem pure_weyl_conformal_zero_reflection
    (k : ℝ) (pot : StretchedHorizonPotential)
    (h_no_lqc : pot.V_LQC = 0) (h_no_anom : pot.V_anom = 0) :
    horizonBarrierBaseReflectivity k pot = 0 := by
  unfold horizonBarrierBaseReflectivity totalBarrierPotential
  rw [h_no_lqc, h_no_anom]
  simp

/-- ТЕОРЕМА 2 (Генерация ненулевого R₀ ∈ (0, 1) за счёт отскока LQC и конформной аномалии):
    Как только на растянутом горизонте возникает ненулевой барьер нарушения конформной
    инвариантности (V_LQC + V_anom > 0) для любой моды с k ≠ 0, базовый коэффициент
    отражения строго положителен и ограничен единицей: 0 < R₀ < 1 -/
theorem lqc_bounce_anomaly_generates_nonzero_reflection
    (k : ℝ) (hk : k ≠ 0) (pot : StretchedHorizonPotential)
    (h_breaking : 0 < totalBarrierPotential pot) :
    0 < horizonBarrierBaseReflectivity k pot ∧
    horizonBarrierBaseReflectivity k pot < 1 := by
  unfold horizonBarrierBaseReflectivity
  have hk2_pos : 0 < 4 * k ^ 2 := by positivity
  have h_denom_pos : 0 < totalBarrierPotential pot + 4 * k ^ 2 := by linarith
  refine ⟨div_pos h_breaking h_denom_pos, ?_⟩
  rw [div_lt_one h_denom_pos]
  linarith

-- ============================================================================
-- 2. АНТИВАКУУМНЫЙ СВИДЕТЕЛЬ ДЛЯ ГЕНЕРАЦИИ БАРЬЕРА НА РАСТЯНУТОМ ГОРИЗОНТЕ
-- ============================================================================

theorem witness_horizon_barrier_reflection :
    ∃ (pot : StretchedHorizonPotential),
      horizonBarrierBaseReflectivity 1 pot = 1 / 5 ∧
      0 < horizonBarrierBaseReflectivity 1 pot ∧
      horizonBarrierBaseReflectivity 1 pot < 1 := by
  let pot : StretchedHorizonPotential := {
    V_LQC := 1
    V_anom := 0
    h_lqc_nn := zero_le_one
    h_anom_nn := le_rfl
  }
  have h_val : horizonBarrierBaseReflectivity 1 pot = 1 / 5 := by
    unfold horizonBarrierBaseReflectivity totalBarrierPotential
    dsimp [pot]
    norm_num
  have h_b := lqc_bounce_anomaly_generates_nonzero_reflection 1 one_ne_zero pot
    (by unfold totalBarrierPotential; dsimp [pot]; norm_num)
  exact ⟨pot, h_val, h_b.1, h_b.2⟩

end NavierStokesHorizonBarrier
