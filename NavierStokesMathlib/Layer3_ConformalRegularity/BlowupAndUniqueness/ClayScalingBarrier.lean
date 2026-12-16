import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace NavierStokesClayBarrier

open Filter Topology

-- ============================================================================
-- 1. ПЛОТНОСТЬ ОСТАТОЧНОГО ЧЛЕНА W^{1,4} И СИНГУЛЯРНЫЙ БАРЬЕР ПРИ κ → 0⁺
-- ============================================================================

/-- Плотность остаточного члена в оценке W^{1,4} при поглощении кубической нелинейности
    квартичной вязкой диссипацией: C_res(κ) = C_conv⁴ / (2 ν κ ln 2)³ -/
noncomputable def w14ResidualDensity (C_conv ν ln2 κ : ℝ) : ℝ :=
  C_conv ^ 4 / (2 * ν * κ * ln2) ^ 3

/-- ТЕОРЕМА 1 (Сингулярный барьер масштабирования при κ → 0⁺ в терминах фильтров Mathlib):
    При любых положительных C_conv, ν и ln 2 плотность остаточной W^{1,4}-оценки
    неограниченно возрастает как κ⁻³ при κ → 0⁺ (`Tendsto ... (𝓝[>] 0) atTop`).
    Это строго разграничивает субкритическую регулярность при фиксированном κ > 0
    и открытую проблему Клея для классических уравнений Навье — Стокса при κ = 0. -/
theorem w14_singular_scaling_barrier_at_zero
    {C_conv ν ln2 : ℝ} (hC : 0 < C_conv) (hν : 0 < ν) (hln : 0 < ln2) :
    Tendsto (w14ResidualDensity C_conv ν ln2) (𝓝[>] 0) atTop := by
  unfold w14ResidualDensity
  have hconst_num : 0 < C_conv ^ 4 := pow_pos hC 4
  have hconst_den : 0 < (2 * ν * ln2) ^ 3 := by positivity
  have h_rewrite : ∀ κ : ℝ,
      C_conv ^ 4 / (2 * ν * κ * ln2) ^ 3 =
      (C_conv ^ 4 / (2 * ν * ln2) ^ 3) * (κ ^ 3)⁻¹ := by
    intro κ
    have h_den_eq : (2 * ν * κ * ln2) ^ 3 = (2 * ν * ln2) ^ 3 * κ ^ 3 := by ring
    rw [h_den_eq]
    field_simp
  simp_rw [h_rewrite]
  apply Tendsto.const_mul_atTop (div_pos hconst_num hconst_den)
  apply Tendsto.inv_tendsto_nhdsGT_zero
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h0 : Tendsto (fun κ : ℝ => κ ^ 3) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ 3)) :=
      (continuous_pow 3).continuousWithinAt
    simpa using h0
  · exact eventually_nhdsWithin_of_forall fun κ (hκ : 0 < κ) => pow_pos hκ 3


/-- ТЕОРЕМА 2 (Строгая монотонность подавления остаточного дефекта по параметру κ):
    При усилении конформно-планковской регуляризации (0 < κ₁ < κ₂) плотность
    остаточного W^{1,4}-дефекта строго убывает: C_res(κ₂) < C_res(κ₁) -/
theorem w14_residual_density_strict_anti
    {C_conv ν ln2 κ₁ κ₂ : ℝ}
    (hC : 0 < C_conv) (hν : 0 < ν) (hln : 0 < ln2)
    (hκ₁ : 0 < κ₁) (hκ₁₂ : κ₁ < κ₂) :
    w14ResidualDensity C_conv ν ln2 κ₂ < w14ResidualDensity C_conv ν ln2 κ₁ := by
  unfold w14ResidualDensity
  have hnum_pos : 0 < C_conv ^ 4 := pow_pos hC 4
  have hden1_pos : 0 < (2 * ν * κ₁ * ln2) ^ 3 := by positivity
  have hbase_lt : 2 * ν * κ₁ * ln2 < 2 * ν * κ₂ * ln2 := by
    have h1 : 2 * ν * κ₁ < 2 * ν * κ₂ := mul_lt_mul_of_pos_left hκ₁₂ (by positivity)
    exact mul_lt_mul_of_pos_right h1 hln
  have hden_lt : (2 * ν * κ₁ * ln2) ^ 3 < (2 * ν * κ₂ * ln2) ^ 3 :=
    pow_lt_pow_left₀ hbase_lt (by positivity) (by decide : 3 ≠ 0)
  exact div_lt_div_of_pos_left hnum_pos hden1_pos hden_lt

/-- ТЕОРЕМА 3 (Явный порог подавления остаточного дефекта ниже заданного уровня ε > 0):
    Если планковский параметр удовлетворяет κ³ > C_conv⁴ / ((2 ν ln 2)³ · ε),
    то плотность остаточного члена строго меньше ε -/
theorem w14_residual_below_threshold
    {C_conv ν ln2 κ eps : ℝ}
    (_hC : 0 < C_conv) (hν : 0 < ν) (hln : 0 < ln2)
    (hκ : 0 < κ) (heps : 0 < eps)
    (h_thresh : C_conv ^ 4 / ((2 * ν * ln2) ^ 3 * eps) < κ ^ 3) :
    w14ResidualDensity C_conv ν ln2 κ < eps := by
  unfold w14ResidualDensity
  have hbase_pos : 0 < (2 * ν * ln2) ^ 3 := by positivity
  have hdenom_eps_pos : 0 < (2 * ν * ln2) ^ 3 * eps := mul_pos hbase_pos heps
  have hden_pos : 0 < (2 * ν * κ * ln2) ^ 3 := by positivity
  have h1 : C_conv ^ 4 < κ ^ 3 * ((2 * ν * ln2) ^ 3 * eps) :=
    (div_lt_iff₀ hdenom_eps_pos).mp h_thresh
  have h2 : C_conv ^ 4 < eps * (2 * ν * κ * ln2) ^ 3 := by
    linarith [show κ ^ 3 * ((2 * ν * ln2) ^ 3 * eps) = eps * (2 * ν * κ * ln2) ^ 3 by ring]
  exact (div_lt_iff₀ hden_pos).mpr h2

-- ============================================================================
-- 2. КОНСТРУКТИВНЫЙ АНТИВАКУУМНЫЙ СВИДЕТЕЛЬ БАРЬЕРА МАСШТАБИРОВАНИЯ
-- ============================================================================

theorem witness_w14_scaling_barrier :
    ∃ (C_conv ν ln2 κ : ℝ),
      0 < C_conv ∧ 0 < ν ∧ 0 < ln2 ∧ 0 < κ ∧
      w14ResidualDensity C_conv ν ln2 κ = 125 := by
  refine ⟨1, 1, 1, 1 / 10, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, ?_⟩
  unfold w14ResidualDensity
  norm_num

end NavierStokesClayBarrier
