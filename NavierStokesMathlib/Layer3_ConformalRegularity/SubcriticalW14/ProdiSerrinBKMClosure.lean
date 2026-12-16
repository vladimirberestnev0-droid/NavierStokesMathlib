import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace NavierStokesProdiSerrinBKM

open MeasureTheory Set

-- ============================================================================
-- 1. ПОЧЕМУ ОДНОГО L⁴_{t,x} НЕДОСТАТОЧНО ПО КРИТЕРИЮ ПРОДИ — СЕРРИНА В 3D
-- ============================================================================

/-- Показатель критичности Проди — Серрина для пространства L^p_t L^q_x в размерности d = 3:
    критическое условие гладкости имеет вид 2/p + 3/q ≤ 1 -/
noncomputable def prodiSerrinExponent3D (p q : ℝ) : ℝ :=
  2 / p + 3 / q

/-- ТЕОРЕМА 1 (Нарушение индекса Проди — Серрина для пространства L⁴_t L⁴_x в 3D):
    Для p = 4, q = 4 выполнено 2/4 + 3/4 = 5/4 > 1, поэтому одного только
    интегрального контроля ‖∇u‖_{L⁴_{t,x}} < ∞ недостаточно для автоматического
    вывода C^∞-гладкости без оценки вторых производных (палинстрофии H²) -/
theorem l4_spacetime_violates_prodi_serrin_3d :
    prodiSerrinExponent3D 4 4 = 5 / 4 ∧ 1 < prodiSerrinExponent3D 4 4 := by
  unfold prodiSerrinExponent3D
  norm_num

-- ============================================================================
-- 2. КАК ПАЛИНСТРОФИЯ H² ЗАМЫКАЕТ КРИТЕРИЙ БИЛА — КАТО — МАЙДЫ (L¹_t L∞_x)
-- ============================================================================

/-- Бюджет регулярности второго порядка на [0, T] при фиксированном κ > 0:
    1) Пространственное вложение Агмона: ‖ω(t)‖_{L∞} ≤ C_Agmon · √(H₂(t));
    2) Замкнутый интегральный бюджет палинстрофии: ∫₀ᵀ H₂(t) dt ≤ B_H2(κ) < ∞ -/
structure SecondOrderPalinstrophyBudget (T C_Agmon B_H2 : ℝ) where
  hT : 0 ≤ T
  hC_nonneg : 0 ≤ C_Agmon
  hB_nonneg : 0 ≤ B_H2
  /-- Поточечная норма завихрённости ‖ω(t)‖_{L∞} -/
  vortLinf : ℝ → ℝ
  /-- Поточечная палинстрофия H₂(t) = ‖Δu(t)‖_{L²}² -/
  palinstrophy : ℝ → ℝ
  h_vort_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ vortLinf t
  h_pal_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ palinstrophy t
  /-- Оценка Агмона на торе 𝕋³ (с константой C_Agmon = √(Z₃(2))):
      ‖ω(t)‖_{L∞} ≤ C_Agmon · √(H₂(t)) -/
  h_agmon_pointwise : ∀ t ∈ Icc (0 : ℝ) T,
    vortLinf t ≤ C_Agmon * Real.sqrt (palinstrophy t)
  /-- Интегральный бюджет палинстрофии из `NonlinearH2CrossGradientClosure`:
      ∫₀ᵀ H₂(t) dt ≤ B_H2 -/
  h_palinstrophy_int_bound : (∫ t in (0 : ℝ)..T, palinstrophy t) ≤ B_H2
  h_vort_int : IntervalIntegrable vortLinf volume 0 T
  h_pal_int : IntervalIntegrable palinstrophy volume 0 T
-- ============================================================================
-- 3. ВЫВОД КРИТЕРИЯ БИЛА — КАТО — МАЙДЫ И БАРЬЕР МАСШТАБИРОВАНИЯ κ → 0⁺
-- ============================================================================

theorem palinstrophy_budget_implies_bkm_integral_finite
    {T C_Agmon B_H2 : ℝ} (bud : SecondOrderPalinstrophyBudget T C_Agmon B_H2) :
    (∫ t in (0 : ℝ)..T, bud.vortLinf t) ≤ C_Agmon * Real.sqrt (T * B_H2) := by
  have hT : 0 ≤ T := bud.hT
  have hC : 0 ≤ C_Agmon := bud.hC_nonneg
  have hB : 0 ≤ B_H2 := bud.hB_nonneg
  have h_const_int : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 T :=
    intervalIntegrable_const
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  · rcases eq_or_lt_of_le hC with rfl | hC_pos
    · have h_v0 : ∀ t ∈ Icc (0 : ℝ) T, bud.vortLinf t ≤ 0 := by
        intro t ht
        have h1 := bud.h_agmon_pointwise t ht
        linarith
      have h_int_le0 : (∫ t in (0 : ℝ)..T, bud.vortLinf t) ≤ ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
        intervalIntegral.integral_mono_on hT_pos.le bud.h_vort_int intervalIntegrable_const h_v0
      simp at h_int_le0 ⊢
      exact h_int_le0
    · rcases eq_or_lt_of_le hB with rfl | hB_pos
      · have h_all_eps : ∀ eps : ℝ, 0 < eps → (∫ t in (0 : ℝ)..T, bud.vortLinf t) ≤ eps := by
          intro eps heps
          let lam : ℝ := eps / T
          have hlam_pos : 0 < lam := div_pos heps hT_pos
          have h_pt : ∀ t ∈ Icc (0 : ℝ) T,
              bud.vortLinf t ≤ (C_Agmon ^ 2 / (4 * lam)) * bud.palinstrophy t + lam * (1 : ℝ) := by
            intro t ht
            have h_ag := bud.h_agmon_pointwise t ht
            have h_pal := bud.h_pal_nn t ht
            have h_sq_sqrt : (Real.sqrt (bud.palinstrophy t)) ^ 2 = bud.palinstrophy t :=
              Real.sq_sqrt h_pal
            have h_sq : 0 ≤ ((C_Agmon / (2 * Real.sqrt lam)) * Real.sqrt (bud.palinstrophy t) -
                Real.sqrt lam) ^ 2 := sq_nonneg _
            have h_sq_lam : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt hlam_pos.le
            have h_cancel : (C_Agmon / (2 * Real.sqrt lam)) * Real.sqrt lam = C_Agmon / 2 := by
              have h_ne : Real.sqrt lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlam_pos)
              field_simp
            have h_young : C_Agmon * Real.sqrt (bud.palinstrophy t) ≤
                (C_Agmon ^ 2 / (4 * lam)) * bud.palinstrophy t + lam := by
              have h_expand :
                  ((C_Agmon / (2 * Real.sqrt lam)) * Real.sqrt (bud.palinstrophy t) - Real.sqrt lam) ^ 2 =
                  (C_Agmon ^ 2 / (4 * lam)) * bud.palinstrophy t + lam -
                    C_Agmon * Real.sqrt (bud.palinstrophy t) := by
                calc ((C_Agmon / (2 * Real.sqrt lam)) * Real.sqrt (bud.palinstrophy t) - Real.sqrt lam) ^ 2
                    = (C_Agmon ^ 2 / (4 * (Real.sqrt lam) ^ 2)) * (Real.sqrt (bud.palinstrophy t)) ^ 2 +
                      (Real.sqrt lam) ^ 2 -
                      2 * ((C_Agmon / (2 * Real.sqrt lam)) * Real.sqrt lam) * Real.sqrt (bud.palinstrophy t) := by ring
                  _ = (C_Agmon ^ 2 / (4 * lam)) * bud.palinstrophy t + lam -
                      C_Agmon * Real.sqrt (bud.palinstrophy t) := by
                        rw [h_sq_lam, h_sq_sqrt, h_cancel]; ring
              linarith
            linarith
          have h_mono := intervalIntegral.integral_mono_on hT_pos.le bud.h_vort_int
            ((bud.h_pal_int.const_mul _).add (h_const_int.const_mul lam)) h_pt
          rw [intervalIntegral.integral_add (bud.h_pal_int.const_mul _) (h_const_int.const_mul lam),
              intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h_mono
          have h_nonneg_coeff : 0 ≤ C_Agmon ^ 2 / (4 * lam) := by positivity
          have h_term1_le0 : (C_Agmon ^ 2 / (4 * lam)) * (∫ t in (0 : ℝ)..T, bud.palinstrophy t) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos h_nonneg_coeff bud.h_palinstrophy_int_bound
          have h_lamT : lam * T = eps := by
            dsimp [lam]; exact div_mul_cancel₀ eps (ne_of_gt hT_pos)
          linarith
        have h_le0 : (∫ t in (0 : ℝ)..T, bud.vortLinf t) ≤ 0 := by
          by_contra h_pos
          push Not at h_pos
          have h1 := h_all_eps ((∫ t in (0 : ℝ)..T, bud.vortLinf t) / 2) (by linarith)
          linarith
        simp only [mul_zero, Real.sqrt_zero]
        exact h_le0
      · let lam : ℝ := (C_Agmon / 2) * Real.sqrt (B_H2 / T)
        have h_ratio_pos : 0 < B_H2 / T := div_pos hB_pos hT_pos
        have h_sqrt_ratio_pos : 0 < Real.sqrt (B_H2 / T) := Real.sqrt_pos.mpr h_ratio_pos
        have hlam_pos : 0 < lam := by dsimp [lam]; positivity
        have h_pt : ∀ t ∈ Icc (0 : ℝ) T,
            bud.vortLinf t ≤ (C_Agmon ^ 2 / (4 * lam)) * bud.palinstrophy t + lam * (1 : ℝ) := by
          intro t ht
          have h_ag := bud.h_agmon_pointwise t ht
          have h_pal := bud.h_pal_nn t ht
          have h_sq_sqrt : (Real.sqrt (bud.palinstrophy t)) ^ 2 = bud.palinstrophy t :=
            Real.sq_sqrt h_pal
          have h_sq : 0 ≤ ((C_Agmon / (2 * Real.sqrt lam)) * Real.sqrt (bud.palinstrophy t) -
              Real.sqrt lam) ^ 2 := sq_nonneg _
          have h_sq_lam : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt hlam_pos.le
          have h_cancel : (C_Agmon / (2 * Real.sqrt lam)) * Real.sqrt lam = C_Agmon / 2 := by
            have h_ne : Real.sqrt lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlam_pos)
            field_simp
          have h_young : C_Agmon * Real.sqrt (bud.palinstrophy t) ≤
              (C_Agmon ^ 2 / (4 * lam)) * bud.palinstrophy t + lam := by
            have h_expand :
                ((C_Agmon / (2 * Real.sqrt lam)) * Real.sqrt (bud.palinstrophy t) - Real.sqrt lam) ^ 2 =
                (C_Agmon ^ 2 / (4 * lam)) * bud.palinstrophy t + lam -
                  C_Agmon * Real.sqrt (bud.palinstrophy t) := by
              calc ((C_Agmon / (2 * Real.sqrt lam)) * Real.sqrt (bud.palinstrophy t) - Real.sqrt lam) ^ 2
                  = (C_Agmon ^ 2 / (4 * (Real.sqrt lam) ^ 2)) * (Real.sqrt (bud.palinstrophy t)) ^ 2 +
                    (Real.sqrt lam) ^ 2 -
                    2 * ((C_Agmon / (2 * Real.sqrt lam)) * Real.sqrt lam) * Real.sqrt (bud.palinstrophy t) := by ring
                _ = (C_Agmon ^ 2 / (4 * lam)) * bud.palinstrophy t + lam -
                    C_Agmon * Real.sqrt (bud.palinstrophy t) := by
                      rw [h_sq_lam, h_sq_sqrt, h_cancel]; ring
            linarith
          linarith
        have h_mono := intervalIntegral.integral_mono_on hT_pos.le bud.h_vort_int
          ((bud.h_pal_int.const_mul _).add (h_const_int.const_mul lam)) h_pt
        rw [intervalIntegral.integral_add (bud.h_pal_int.const_mul _) (h_const_int.const_mul lam),
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h_mono
        have h_nonneg_coeff : 0 ≤ C_Agmon ^ 2 / (4 * lam) := by positivity
        have h_bound_B : (C_Agmon ^ 2 / (4 * lam)) * (∫ t in (0 : ℝ)..T, bud.palinstrophy t) ≤
            (C_Agmon ^ 2 / (4 * lam)) * B_H2 :=
          mul_le_mul_of_nonneg_left bud.h_palinstrophy_int_bound h_nonneg_coeff
        have h_sq_ratio : (Real.sqrt (B_H2 / T)) ^ 2 = B_H2 / T := Real.sq_sqrt h_ratio_pos.le
        have h_prod_sqrt : Real.sqrt (B_H2 / T) * T = Real.sqrt (T * B_H2) := by
          have h_eq : B_H2 / T * T ^ 2 = T * B_H2 := by
            have hT_ne : T ≠ 0 := ne_of_gt hT_pos
            field_simp
          calc Real.sqrt (B_H2 / T) * T
              = Real.sqrt (B_H2 / T) * Real.sqrt (T ^ 2) := by rw [Real.sqrt_sq hT_pos.le]
            _ = Real.sqrt ((B_H2 / T) * T ^ 2) := by rw [← Real.sqrt_mul h_ratio_pos.le]
            _ = Real.sqrt (T * B_H2) := by rw [h_eq]
        have h_opt_sum : (C_Agmon ^ 2 / (4 * lam)) * B_H2 + lam * T = C_Agmon * Real.sqrt (T * B_H2) := by
          have hC_ne : C_Agmon ≠ 0 := ne_of_gt hC_pos
          have hT_ne : T ≠ 0 := ne_of_gt hT_pos
          have hsr_ne : Real.sqrt (B_H2 / T) ≠ 0 := ne_of_gt h_sqrt_ratio_pos
          have h_t1 : (C_Agmon ^ 2 / (4 * lam)) * B_H2 = (C_Agmon / 2) * Real.sqrt (T * B_H2) := by
            calc (C_Agmon ^ 2 / (4 * ((C_Agmon / 2) * Real.sqrt (B_H2 / T)))) * B_H2
                = (C_Agmon / 2) * (B_H2 / Real.sqrt (B_H2 / T)) := by field_simp; norm_num
              _ = (C_Agmon / 2) * (((Real.sqrt (B_H2 / T)) ^ 2 * T) / Real.sqrt (B_H2 / T)) := by
                    rw [h_sq_ratio]; congr 2; field_simp
              _ = (C_Agmon / 2) * (Real.sqrt (B_H2 / T) * T) := by congr 1; field_simp
              _ = (C_Agmon / 2) * Real.sqrt (T * B_H2) := by rw [h_prod_sqrt]

          have h_t2 : lam * T = (C_Agmon / 2) * Real.sqrt (T * B_H2) := by
            dsimp [lam]
            rw [mul_assoc, h_prod_sqrt]
          rw [h_t1, h_t2]
          ring
        linarith

theorem clay_limit_scaling_barrier_blowup
    (C0 M : ℝ) (hC0 : 0 < C0) (hM : 0 < M) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ kappa : ℝ, 0 < kappa → kappa < delta → M < C0 / kappa ^ 3 := by
  let delta : ℝ := min 1 (C0 / (2 * M))
  have hdelta_pos : 0 < delta := by
    dsimp [delta]
    exact lt_min zero_lt_one (by positivity)
  refine ⟨delta, hdelta_pos, ?_⟩
  intro kappa hkap_pos hkap_lt
  have hkap_lt1 : kappa < 1 := lt_of_lt_of_le hkap_lt (min_le_left _ _)
  have hkap_lt_ratio : kappa < C0 / (2 * M) := lt_of_lt_of_le hkap_lt (min_le_right _ _)
  have hkap3_lt : kappa ^ 3 < kappa := by
    have hk2 : kappa ^ 2 < 1 := by nlinarith
    nlinarith
  have hkap3_pos : 0 < kappa ^ 3 := by positivity
  have h_2M_kap : 2 * M * kappa < C0 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * M)).mp hkap_lt_ratio
    linarith
  rw [lt_div_iff₀ hkap3_pos]
  nlinarith


-- ============================================================================
-- 4. АНТИВАКУУМНЫЙ СВИДЕТЕЛЬ ДЛЯ ЗАМЫКАНИЯ ПРОДИ — СЕРРИНА И БКМ
-- ============================================================================

theorem witness_prodi_serrin_bkm_closure :
    ∃ (bud : SecondOrderPalinstrophyBudget 1 1 1),
      (∫ t in (0 : ℝ)..1, bud.vortLinf t) ≤ 1 := by
  let bud : SecondOrderPalinstrophyBudget 1 1 1 := {
    hT := zero_le_one
    hC_nonneg := zero_le_one
    hB_nonneg := zero_le_one
    vortLinf := fun _ => 1
    palinstrophy := fun _ => 1
    h_vort_nn := fun _ _ => zero_le_one
    h_pal_nn := fun _ _ => zero_le_one
    h_agmon_pointwise := fun _ _ => by norm_num
    h_palinstrophy_int_bound := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    h_vort_int := intervalIntegrable_const
    h_pal_int := intervalIntegrable_const
  }
  have h_bkm := palinstrophy_budget_implies_bkm_integral_finite bud
  rw [one_mul, one_mul, Real.sqrt_one] at h_bkm
  exact ⟨bud, h_bkm⟩


end NavierStokesProdiSerrinBKM
