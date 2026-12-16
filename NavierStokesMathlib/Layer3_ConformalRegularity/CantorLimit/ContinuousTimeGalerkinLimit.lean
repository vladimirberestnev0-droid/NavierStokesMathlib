import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import NavierStokesMathlib.Layer2_SpectralGalerkin.GalerkinODEs.GalerkinLimitN
import NavierStokesMathlib.Layer3_ConformalRegularity.CantorLimit.CantorDiagonalGalerkin

open Real Set Filter Topology
open NavierStokesFourierSobolev NavierStokesGalerkinLimit NavierStokesCantorGalerkin

namespace NavierStokesContinuousTimeLimit

-- ============================================================================
-- 1. ВСЮДУ ПЛОТНОСТЬ РАЦИОНАЛЬНЫХ ТОЧЕК ℚ ∩ [0, T] В ОТРЕЗКЕ [0, T] (T > 0)
-- ============================================================================

/-- ЛЕММА 1 (Конструктивная плотность ℚ ∩ [0, T] в [0, T] при T > 0):
    Для любого вещественного t ∈ [0, T] и любого δ > 0 существует рациональное число q : ℚ
    такое, что (q : ℝ) ∈ [0, T] и |t - (q : ℝ)| < δ -/
lemma exists_rat_in_Icc_near (T t δ : ℝ) (hT : 0 < T) (ht : t ∈ Icc 0 T) (hδ : 0 < δ) :
    ∃ q : ℚ, (q : ℝ) ∈ Icc 0 T ∧ |t - (q : ℝ)| < δ := by
  by_cases ht0 : t = 0
  · refine ⟨0, ⟨by simp, by simp [le_of_lt hT]⟩, ?_⟩
    rw [ht0]
    simpa using hδ
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have h_low_lt : max 0 (t - δ / 2) < t := max_lt ht_pos (by linarith)
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn h_low_lt
    have hq_nonneg : 0 ≤ (q : ℝ) := le_trans (le_max_left 0 _) (le_of_lt hq_gt)
    have hq_le_T : (q : ℝ) ≤ T := le_trans (le_of_lt hq_lt) ht.2
    have hq_gt_sub : t - δ / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_gt
    refine ⟨q, ⟨hq_nonneg, hq_le_T⟩, ?_⟩
    rw [abs_lt]
    constructor <;> linarith

-- ============================================================================
-- 2. ПРОДОЛЖЕНИЕ СХОДИМОСТИ С ℚ ∩ [0, T] НА ВЕСЬ ОТРЕЗОК [0, T] (МЕТОД 3-ЭПСИЛОН)
-- ============================================================================

/-- ТЕОРЕМА 2 (Точечная и равномерная сходимость на всём непрерывном отрезке [0, T]):
    Если последовательность функций f_j : ℝ → ℝ равностепенно липшицева на [0, T]
    (|f_j(t) - f_j(s)| ≤ M |t - s|) и сходится в каждой рациональной точке q ∈ ℚ ∩ [0, T]
    к липшицевой предельной функции f_lim : ℝ → ℝ (|f_lim(t) - f_lim(s)| ≤ M |t - s|),
    то f_j(t) → f_lim(t) при j → ∞ для ВСЕХ вещественных моментов времени t ∈ [0, T] -/
theorem tendsto_on_Icc_from_dense_rat
    (f_seq : ℕ → ℝ → ℝ) (f_lim : ℝ → ℝ) (T M : ℝ)
    (hT : 0 < T) (hM : 0 ≤ M)
    (h_equi : ∀ (j : ℕ) (s t : ℝ), s ∈ Icc 0 T → t ∈ Icc 0 T →

      |f_seq j t - f_seq j s| ≤ M * |t - s|)
    (h_lim_lip : ∀ (s t : ℝ), s ∈ Icc 0 T → t ∈ Icc 0 T →

      |f_lim t - f_lim s| ≤ M * |t - s|)
    (h_rat_conv : ∀ q : ℚ, (q : ℝ) ∈ Icc 0 T →
      Tendsto (fun j ↦ f_seq j (q : ℝ)) atTop (nhds (f_lim (q : ℝ))))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Tendsto (fun j ↦ f_seq j t) atTop (nhds (f_lim t)) := by
  have _ := hM
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM1_pos : 0 < M + 1 := by linarith
  have hδ_pos : 0 < ε / (3 * (M + 1)) := by positivity
  obtain ⟨q, hq_mem, hq_dist⟩ := exists_rat_in_Icc_near T t (ε / (3 * (M + 1))) hT ht hδ_pos
  have h_rat_metric := Metric.tendsto_atTop.mp (h_rat_conv q hq_mem) (ε / 3) (by linarith)
  obtain ⟨N₀, hN₀⟩ := h_rat_metric
  refine ⟨N₀, fun j hj ↦ ?_⟩
  rw [Real.dist_eq]
  have h_mid : |f_seq j (q : ℝ) - f_lim (q : ℝ)| < ε / 3 := by
    have h0 := hN₀ j hj
    rwa [Real.dist_eq] at h0
  have h_left : |f_seq j t - f_seq j (q : ℝ)| < ε / 3 := by
    have h1 := h_equi j (q : ℝ) t hq_mem ht
    have h2 : M * |t - (q : ℝ)| ≤ (M + 1) * |t - (q : ℝ)| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3 : (M + 1) * |t - (q : ℝ)| < (M + 1) * (ε / (3 * (M + 1))) :=
      mul_lt_mul_of_pos_left hq_dist hM1_pos
    have h4 : (M + 1) * (ε / (3 * (M + 1))) = ε / 3 := by
      have : M + 1 ≠ 0 := ne_of_gt hM1_pos
      field_simp
    linarith
  have h_right : |f_lim (q : ℝ) - f_lim t| < ε / 3 := by
    have h1 := h_lim_lip t (q : ℝ) ht hq_mem
    have h2 : M * |(q : ℝ) - t| = M * |t - (q : ℝ)| := by rw [abs_sub_comm]
    have h3 : M * |t - (q : ℝ)| ≤ (M + 1) * |t - (q : ℝ)| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h4 : (M + 1) * |t - (q : ℝ)| < (M + 1) * (ε / (3 * (M + 1))) :=
      mul_lt_mul_of_pos_left hq_dist hM1_pos
    have h5 : (M + 1) * (ε / (3 * (M + 1))) = ε / 3 := by
      have : M + 1 ≠ 0 := ne_of_gt hM1_pos
      field_simp
    linarith
  have h_tri : |f_seq j t - f_lim t| ≤

      |f_seq j t - f_seq j (q : ℝ)| + |f_seq j (q : ℝ) - f_lim (q : ℝ)| + |f_lim (q : ℝ) - f_lim t| := by
    calc |f_seq j t - f_lim t|
      _ = |(f_seq j t - f_seq j (q : ℝ)) + (f_seq j (q : ℝ) - f_lim (q : ℝ)) + (f_lim (q : ℝ) - f_lim t)| := by
          congr 1; ring
      _ ≤ |(f_seq j t - f_seq j (q : ℝ)) + (f_seq j (q : ℝ) - f_lim (q : ℝ))| + |f_lim (q : ℝ) - f_lim t| :=
          abs_add_le _ _
      _ ≤ |f_seq j t - f_seq j (q : ℝ)| + |f_seq j (q : ℝ) - f_lim (q : ℝ)| + |f_lim (q : ℝ) - f_lim t| := by
          linarith [abs_add_le (f_seq j t - f_seq j (q : ℝ)) (f_seq j (q : ℝ) - f_lim (q : ℝ))]
  linarith

-- ============================================================================
-- 3. ГЛОБАЛЬНАЯ СОБОЛЕВСКАЯ H^m-РЕГУЛЯРНОСТЬ НА ВСЁМ ОТРЕЗКЕ ВРЕМЕНИ [0, T]
-- ============================================================================

/-- ТЕОРЕМА 3 (Завершение цикла Фаэдо — Галёркина — Арцела — Асколи на [0, T] × 𝕋³):
    Вдоль единой диагональной подпоследовательности Кантора φ : ℕ → ℕ
    непрерывное по времени предельное поле ω̂_lim(t, k) удовлетворяет:
    1) Поточечной сходимости ω̂_{φ(j)}(t, k) → ω̂_lim(t, k) для ВСЕХ t ∈ [0, T] и ВСЕХ k ∈ ℤ³;
    2) Глобальной соболевской H^m-оценке ∑_{k ∈ S} ⟨k⟩^{2m} |ω̂_lim(t, k)|² ≤ B_m
       в КАЖДЫЙ вещественный момент времени t ∈ [0, T] и на любом конечном наборе мод S -/
theorem continuous_time_global_hm_limit
    (omega_hat : ℕ → ℝ → Lattice3 → ℝ)
    (omega_lim_real : ℝ → Lattice3 → ℝ)
    (φ : ℕ → ℕ) (T : ℝ) (M_mode : Lattice3 → ℝ) (m : ℕ) (B_m : ℝ)
    (hT : 0 < T)
    (hM_nonneg : ∀ k : Lattice3, 0 ≤ M_mode k)
    (h_equi : ∀ (N : ℕ) (k : Lattice3) (s t : ℝ), s ∈ Icc 0 T → t ∈ Icc 0 T →

      |omega_hat N t k - omega_hat N s k| ≤ M_mode k * |t - s|)
    (h_lim_lip : ∀ (k : Lattice3) (s t : ℝ), s ∈ Icc 0 T → t ∈ Icc 0 T →

      |omega_lim_real t k - omega_lim_real s k| ≤ M_mode k * |t - s|)
    (h_rat_conv : ∀ (k : Lattice3) (q : ℚ), (q : ℝ) ∈ Icc 0 T →
      Tendsto (fun j ↦ omega_hat (φ j) (q : ℝ) k) atTop (nhds (omega_lim_real (q : ℝ) k)))
    (h_unif_hm : ∀ (N : ℕ) (t : ℝ) (S : Finset Lattice3), t ∈ Icc 0 T →
      (∑ k ∈ S, sobolevWeight m k * (omega_hat N t k) ^ 2) ≤ B_m) :
    (∀ (k : Lattice3) (t : ℝ), t ∈ Icc 0 T →
      Tendsto (fun j ↦ omega_hat (φ j) t k) atTop (nhds (omega_lim_real t k))) ∧
    (∀ (t : ℝ) (S : Finset Lattice3), t ∈ Icc 0 T →
      (∑ k ∈ S, sobolevWeight m k * (omega_lim_real t k) ^ 2) ≤ B_m) := by
  have h_all_t_conv : ∀ (k : Lattice3) (t : ℝ), t ∈ Icc 0 T →
      Tendsto (fun j ↦ omega_hat (φ j) t k) atTop (nhds (omega_lim_real t k)) := by
    intro k t ht
    exact tendsto_on_Icc_from_dense_rat
      (fun j τ ↦ omega_hat (φ j) τ k) (fun τ ↦ omega_lim_real τ k)
      T (M_mode k) hT (hM_nonneg k)
      (fun j s r hs hr ↦ h_equi (φ j) k s r hs hr)
      (fun s r hs hr ↦ h_lim_lip k s r hs hr)
      (fun q hq ↦ h_rat_conv k q hq)
      t ht
  have h_all_t_hm : ∀ (t : ℝ) (S : Finset Lattice3), t ∈ Icc 0 T →
      (∑ k ∈ S, sobolevWeight m k * (omega_lim_real t k) ^ 2) ≤ B_m := by
    intro t S ht
    exact galerkin_limit_preserves_sobolev_bound
      (fun j k ↦ omega_hat (φ j) t k) (omega_lim_real t) m B_m
      (fun k ↦ h_all_t_conv k t ht)
      (fun j S' ↦ h_unif_hm (φ j) t S' ht) S
  exact ⟨h_all_t_conv, h_all_t_hm⟩

end NavierStokesContinuousTimeLimit

#print axioms NavierStokesContinuousTimeLimit.exists_rat_in_Icc_near
#print axioms NavierStokesContinuousTimeLimit.tendsto_on_Icc_from_dense_rat
#print axioms NavierStokesContinuousTimeLimit.continuous_time_global_hm_limit
