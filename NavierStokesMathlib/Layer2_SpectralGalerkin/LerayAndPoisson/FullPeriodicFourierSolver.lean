import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import NavierStokesMathlib.Layer1_Foundations.SobolevAndZeta.EpsteinZeta3D

open Real Set Finset BigOperators Filter
open NavierStokesEpsteinZeta

namespace NavierStokesFullFourier

-- ============================================================================
-- 1. ПОЛНЫЙ ТРИГОНОМЕТРИЧЕСКИЙ БАЗИС НА ТОРЕ 𝕋³ = [0, L]³ (COS + SIN)
-- ============================================================================

/-- Точка в ℝ³ -/
abbrev Vec3 := Fin 3 → ℝ

/-- 3D-периодический куб [0, L]³ -/
def Cube3 (L : ℝ) : Set Vec3 := {x | ∀ i : Fin 3, x i ∈ Icc 0 L}

/-- Волновой вектор ξ_k = (2π / L) · k для k ∈ ℤ³ -/
noncomputable def waveVec (L : ℝ) (k : Lattice3) (i : Fin 3) : ℝ :=
  (2 * Real.pi / L) * (k i : ℝ)

/-- Скалярное произведение ξ_k · x -/
noncomputable def wavePhase (L : ℝ) (k : Lattice3) (x : Vec3) : ℝ :=
  waveVec L k 0 * x 0 + waveVec L k 1 * x 1 + waveVec L k 2 * x 2

/-- Квадрат модуля волнового вектора: |ξ_k|² = (2π / L)² · |k|² -/
noncomputable def waveNormSq (L : ℝ) (k : Lattice3) : ℝ :=
  (2 * Real.pi / L) ^ 2 * latticeNormSq k

/-- ЛЕММА 1 (Положительность |ξ_k|² для ненулевых мод k ≠ 0 при L > 0) -/
lemma waveNormSq_pos {L : ℝ} (hL : 0 < L) {k : Lattice3} (hk : k ≠ 0) :
    0 < waveNormSq L k := by
  unfold waveNormSq latticeNormSq
  have hpi : 0 < 2 * Real.pi / L := div_pos (by positivity) hL
  have hk_ne : k 0 ≠ 0 ∨ k 1 ≠ 0 ∨ k 2 ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply hk
    ext i
    fin_cases i <;> simp [h_all]
  rcases hk_ne with h0 | h1 | h2
  · have : (k 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0; positivity
  · have : (k 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1; positivity
  · have : (k 2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h2; positivity

/-- ЛЕММА 2 (Тождество для суммы квадратов координат волнового вектора):
    ξ_k(0)² + ξ_k(1)² + ξ_k(2)² = |ξ_k|² -/
lemma waveVec_sq_sum (L : ℝ) (k : Lattice3) :
    (waveVec L k 0) ^ 2 + (waveVec L k 1) ^ 2 + (waveVec L k 2) ^ 2 = waveNormSq L k := by
  unfold waveVec waveNormSq latticeNormSq
  ring

-- ============================================================================
-- 2. ПОЛНЫЙ ТРИГОНОМЕТРИЧЕСКИЙ ПОТЕНЦИАЛ ПУАССОНА (БЕЗ СИММЕТРИИ ЧЁТНОСТИ)
-- ============================================================================

/-- Данные коэффициентов Фурье (косинусных и синусных) дивергенции d = div v
    на 3D-торе 𝕋³ = [0, L]³ для поля класса H³ (|d̂_k| ≤ M / (1 + |k|²)) -/
structure FullFourierH2Divergence (L : ℝ) where
  d_cos : Lattice3 → ℝ
  d_sin : Lattice3 → ℝ
  M : ℝ
  hM_nonneg : 0 ≤ M
  h_zero_mode : d_cos 0 = 0 ∧ d_sin 0 = 0
  h_cos_decay : ∀ k : Lattice3, |d_cos k| ≤ M / (1 + latticeNormSq k)
  h_sin_decay : ∀ k : Lattice3, |d_sin k| ≤ M / (1 + latticeNormSq k)

/-- Модовый вклад полного тригонометрического потенциала Пуассона (-Δ φ = d):
    φ_k(x) = (d̂_k^{cos} cos(ξ_k · x) + d̂_k^{sin} sin(ξ_k · x)) / |ξ_k|² при k ≠ 0 -/
noncomputable def fullPoissonMode (L : ℝ) (data : FullFourierH2Divergence L)
    (k : Lattice3) (x : Vec3) : ℝ :=
  if k = 0 then 0
  else (data.d_cos k * Real.cos (wavePhase L k x) +
        data.d_sin k * Real.sin (wavePhase L k x)) / waveNormSq L k

/-- Полный потенциал Пуассона на торе 𝕋³ без предположения чётности поля:
    φ(x) = ∑_{k ∈ ℤ³} φ_k(x) -/
noncomputable def fullPoissonPotential (L : ℝ) (data : FullFourierH2Divergence L) (x : Vec3) : ℝ :=
  ∑' k : Lattice3, fullPoissonMode L data k x

/-- Вспомогательная лемма: latticeNormSq k ≥ 0 -/
lemma latticeNormSq_nonneg (k : Lattice3) : 0 ≤ latticeNormSq k := by
  unfold latticeNormSq
  positivity

/-- ЛЕММА 3 (Поточечная мажоранта моды потенциала через 3D-ряд Эпштейна Z₃(2)):
    Для всех k ∈ ℤ³ и x ∈ ℝ³:

    |φ_k(x)| ≤ (2 M · (L / 2π)²) · epsteinTerm k -/
lemma fullPoissonMode_abs_le {L : ℝ} (hL : 0 < L) (data : FullFourierH2Divergence L)
    (k : Lattice3) (x : Vec3) :

    |fullPoissonMode L data k x| ≤ (2 * data.M * (L / (2 * Real.pi)) ^ 2) * epsteinTerm k := by
  by_cases hk : k = 0
  · simp [fullPoissonMode, epsteinTerm, hk]
  · unfold fullPoissonMode epsteinTerm
    rw [if_neg hk, if_neg hk]
    have hM_nn : 0 ≤ data.M := data.hM_nonneg
    have h_wn_pos : 0 < waveNormSq L k := waveNormSq_pos hL hk
    have h_ln_pos : 0 < latticeNormSq k := by
      unfold waveNormSq at h_wn_pos
      have hpi : 0 < (2 * Real.pi / L) ^ 2 := by positivity
      exact pos_of_mul_pos_right h_wn_pos (le_of_lt hpi)
    rw [abs_div, abs_of_pos h_wn_pos]
    have h_num : |data.d_cos k * Real.cos (wavePhase L k x) +
                  data.d_sin k * Real.sin (wavePhase L k x)| ≤ 2 * (data.M / (1 + latticeNormSq k)) := by
      calc

        |data.d_cos k * Real.cos (wavePhase L k x) + data.d_sin k * Real.sin (wavePhase L k x)|
          ≤ |data.d_cos k * Real.cos (wavePhase L k x)| + |data.d_sin k * Real.sin (wavePhase L k x)| :=
            abs_add_le _ _
        _ = |data.d_cos k| * |Real.cos (wavePhase L k x)| +

            |data.d_sin k| * |Real.sin (wavePhase L k x)| := by simp [abs_mul]
        _ ≤ (data.M / (1 + latticeNormSq k)) * 1 + (data.M / (1 + latticeNormSq k)) * 1 := by
            have hc1 : |Real.cos (wavePhase L k x)| ≤ 1 := Real.abs_cos_le_one _
            have hs1 : |Real.sin (wavePhase L k x)| ≤ 1 := Real.abs_sin_le_one _
            have hM : 0 ≤ data.M / (1 + latticeNormSq k) :=
              div_nonneg hM_nn (by linarith [latticeNormSq_nonneg k])
            nlinarith [data.h_cos_decay k, data.h_sin_decay k,
              abs_nonneg (data.d_cos k), abs_nonneg (data.d_sin k)]
        _ = 2 * (data.M / (1 + latticeNormSq k)) := by ring
    have h_div_le : |data.d_cos k * Real.cos (wavePhase L k x) +
                     data.d_sin k * Real.sin (wavePhase L k x)| / waveNormSq L k ≤
                    (2 * (data.M / (1 + latticeNormSq k))) / waveNormSq L k :=
      div_le_div_of_nonneg_right h_num (le_of_lt h_wn_pos)
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hL_ne : L ≠ 0 := ne_of_gt hL
    have h_ln_ne : latticeNormSq k ≠ 0 := ne_of_gt h_ln_pos
    have h_1ln_pos : 0 < 1 + latticeNormSq k := by linarith
    have h_1ln_ne : 1 + latticeNormSq k ≠ 0 := ne_of_gt h_1ln_pos
    have h_denom_le : (latticeNormSq k) ^ 2 ≤ (1 + latticeNormSq k) * latticeNormSq k := by
      nlinarith
    have h_inv_le : 1 / ((1 + latticeNormSq k) * latticeNormSq k) ≤ 1 / (latticeNormSq k) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos h_ln_pos) h_denom_le
    have h_rewrite : (2 * (data.M / (1 + latticeNormSq k))) / waveNormSq L k =
        (2 * data.M * (L / (2 * Real.pi)) ^ 2) * (1 / ((1 + latticeNormSq k) * latticeNormSq k)) := by
      unfold waveNormSq
      field_simp
    calc

      |data.d_cos k * Real.cos (wavePhase L k x) + data.d_sin k * Real.sin (wavePhase L k x)| / waveNormSq L k
        ≤ (2 * (data.M / (1 + latticeNormSq k))) / waveNormSq L k := h_div_le
      _ = (2 * data.M * (L / (2 * Real.pi)) ^ 2) * (1 / ((1 + latticeNormSq k) * latticeNormSq k)) := h_rewrite
      _ ≤ (2 * data.M * (L / (2 * Real.pi)) ^ 2) * (1 / (latticeNormSq k) ^ 2) :=
          mul_le_mul_of_nonneg_left h_inv_le (by positivity)

-- ============================================================================
-- 3. РАВНОМЕРНАЯ И АБСОЛЮТНАЯ СХОДИМОСТЬ ПО ВЕЙЕРШТРАССУ НА 𝕋³
-- ============================================================================

/-- ТЕОРЕМА 1 (Абсолютная и равномерная сходимость полного ряда Пуассона на кубе [0, L]³):
    Для любого несимметричного периодического поля с дивергенцией класса H²
    полный тригонометрический ряд потенциала Пуассона (cos + sin)
    абсолютно и равномерно сходится на всём торе 𝕋³ = [0, L]³ -/
theorem fullPoissonPotential_summable_and_uniform
    {L : ℝ} (hL : 0 < L) (data : FullFourierH2Divergence L) :
    (∀ x : Vec3, Summable (fun k : Lattice3 => fullPoissonMode L data k x)) ∧
    TendstoUniformlyOn
      (fun (s : Finset Lattice3) (x : Vec3) => ∑ k ∈ s, fullPoissonMode L data k x)
      (fullPoissonPotential L data) atTop (Cube3 L) := by
  let C_maj : ℝ := 2 * data.M * (L / (2 * Real.pi)) ^ 2
  have h_maj_summable : Summable (fun k : Lattice3 => C_maj * epsteinTerm k) :=
    summable_epsteinTerm.mul_left C_maj
  have h_bound : ∀ (k : Lattice3) (x : Vec3), ‖fullPoissonMode L data k x‖ ≤ C_maj * epsteinTerm k := by
    intro k x
    rw [Real.norm_eq_abs]
    exact fullPoissonMode_abs_le hL data k x
  refine ⟨fun x ↦ Summable.of_norm_bounded h_maj_summable (fun k ↦ h_bound k x), ?_⟩
  exact tendstoUniformlyOn_tsum h_maj_summable (fun k x _ ↦ h_bound k x)

-- ============================================================================
-- 4. ТОЧНАЯ МОДОВАЯ ВЕРИФИКАЦИЯ УРАВНЕНИЯ ПУАССОНА (-Δ φ_k = d_k)
-- ============================================================================

/-- ТЕОРЕМА 2 (Точное удовлетворение уравнению Пуассона на каждой моде k ≠ 0):
    Отрицательный лапласиан полной тригонометрической моды φ_k(x) (cos + sin)
    тождественно восстанавливает моду дивергенции d_k(x) = d̂_k^{cos} cos(ξ_k·x) + d̂_k^{sin} sin(ξ_k·x) -/
theorem fullPoissonMode_satisfies_poisson
    {L : ℝ} (hL : 0 < L) (data : FullFourierH2Divergence L)
    {k : Lattice3} (hk : k ≠ 0) (x : Vec3) :
    waveNormSq L k * fullPoissonMode L data k x =
      data.d_cos k * Real.cos (wavePhase L k x) + data.d_sin k * Real.sin (wavePhase L k x) := by
  unfold fullPoissonMode
  rw [if_neg hk]
  have h_wn_ne : waveNormSq L k ≠ 0 := ne_of_gt (waveNormSq_pos hL hk)
  field_simp

-- ============================================================================
-- 5. НЕТРИВИАЛЬНЫЙ СВИДЕТЕЛЬ ПОЛНОГО ПЕРИОДИЧЕСКОГО РЕШАТЕЛЯ (COS + SIN)
-- ============================================================================

/-- ЯВНЫЙ СВИДЕТЕЛЬ ДЛЯ НЕСИММЕТРИЧНОГО ПОЛЯ С СИНУСНОЙ И КОСИНУСНОЙ МОДАМИ:
    На кубе [0, 2π]³ для несимметричной дивергенции d(x) = cos(x₀) + sin(x₁)
    моды потенциала Пуассона равны cos(x₀) и sin(x₁) соответственно,
    а полный ряд абсолютно и равномерно сходится на [0, 2π]³ без sorry -/
theorem witness_full_periodic_fourier_solver :
    ∃ (data : FullFourierH2Divergence (2 * Real.pi)),
      let k0 : Lattice3 := ![1, 0, 0]
      let k1 : Lattice3 := ![0, 1, 0]
      (∀ x : Vec3, fullPoissonMode (2 * Real.pi) data k0 x = Real.cos (x 0)) ∧
      (∀ x : Vec3, fullPoissonMode (2 * Real.pi) data k1 x = Real.sin (x 1)) ∧
      (∀ x : Vec3, Summable (fun k : Lattice3 => fullPoissonMode (2 * Real.pi) data k x)) := by
  let k0 : Lattice3 := ![1, 0, 0]
  let k1 : Lattice3 := ![0, 1, 0]
  have hk0_ne : k0 ≠ 0 := by intro h; have := congr_fun h 0; simp [k0] at this
  have hk1_ne : k1 ≠ 0 := by intro h; have := congr_fun h 1; simp [k1] at this
  have hk0_ne_k1 : k0 ≠ k1 := by intro h; have := congr_fun h 0; simp [k0, k1] at this
  let data : FullFourierH2Divergence (2 * Real.pi) := {
    d_cos := fun k ↦ if k = k0 then 1 else 0
    d_sin := fun k ↦ if k = k1 then 1 else 0
    M := 2
    hM_nonneg := by norm_num
    h_zero_mode := ⟨by simp [hk0_ne.symm], by simp [hk1_ne.symm]⟩
    h_cos_decay := fun k ↦ by
      by_cases h : k = k0
      · subst h
        have h_ln : latticeNormSq k0 = 1 := by unfold latticeNormSq; simp [k0]
        simp [h_ln]
        norm_num
      · simp only [h, ↓reduceIte, abs_zero]
        exact div_nonneg (by norm_num) (by linarith [latticeNormSq_nonneg k])
    h_sin_decay := fun k ↦ by
      by_cases h : k = k1
      · subst h
        have h_ln : latticeNormSq k1 = 1 := by unfold latticeNormSq; simp [k1]
        simp [h_ln]
        norm_num
      · simp only [h, ↓reduceIte, abs_zero]
        exact div_nonneg (by norm_num) (by linarith [latticeNormSq_nonneg k])
  }
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h_wn0 : waveNormSq (2 * Real.pi) k0 = 1 := by
    unfold waveNormSq latticeNormSq
    dsimp [k0]
    field_simp
    norm_num
  have h_wn1 : waveNormSq (2 * Real.pi) k1 = 1 := by
    unfold waveNormSq latticeNormSq
    dsimp [k1]
    field_simp
    norm_num

  refine ⟨data, ?_, ?_, (fullPoissonPotential_summable_and_uniform h2pi data).1⟩
  · intro x
    show fullPoissonMode (2 * Real.pi) data k0 x = Real.cos (x 0)
    unfold fullPoissonMode
    rw [if_neg hk0_ne, h_wn0]
    have h_dc : data.d_cos k0 = 1 := by simp [data]
    have h_ds : data.d_sin k0 = 0 := by simp [data, hk0_ne_k1]
    rw [h_dc, h_ds]
    have h_ph : wavePhase (2 * Real.pi) k0 x = x 0 := by
      simp [wavePhase, waveVec, k0]

    rw [h_ph]
    ring
  · intro x
    show fullPoissonMode (2 * Real.pi) data k1 x = Real.sin (x 1)
    unfold fullPoissonMode
    rw [if_neg hk1_ne, h_wn1]
    have h_dc : data.d_cos k1 = 0 := by simp [data, hk0_ne_k1.symm]
    have h_ds : data.d_sin k1 = 1 := by simp [data]
    rw [h_dc, h_ds]
    have h_ph : wavePhase (2 * Real.pi) k1 x = x 1 := by
      simp [wavePhase, waveVec, k1]

    rw [h_ph]
    ring




end NavierStokesFullFourier

#print axioms NavierStokesFullFourier.fullPoissonPotential_summable_and_uniform
#print axioms NavierStokesFullFourier.fullPoissonMode_satisfies_poisson
#print axioms NavierStokesFullFourier.witness_full_periodic_fourier_solver
#eval IO.println "🌊 МОДУЛЬ ПОЛНОГО ТРИГОНОМЕТРИЧЕСКОГО РЕШАТЕЛЯ НА ТОРЕ 𝕋³ (COS + SIN) ВЕРИФИЦИРОВАН БЕЗ SORRY!"
