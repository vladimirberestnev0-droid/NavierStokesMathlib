import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace NavierStokesSpectralCurl

-- ============================================================================
-- 1. ТРЁХМЕРНЫЕ СПЕКТРАЛЬНЫЕ МОДЫ И РОТОР В ПРОСТРАНСТВЕ ФУРЬЕ
-- ============================================================================

/-- Волновой вектор k = (k₀, k₁, k₂) ∈ ℤ³ -/
abbrev WaveVec := Fin 3 → ℤ

/-- Вещественная амплитуда моды поля скорости или завихрённости u_k ∈ ℝ³ -/
abbrev ModeVec := Fin 3 → ℝ

/-- Евклидов квадрат длины волнового вектора |k|² = k₀² + k₁² + k₂² -/
def waveNormSq (k : WaveVec) : ℝ :=
  ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2)

/-- Евклидов квадрат нормы векторной амплитуды |u|² = u₀² + u₁² + u₂² -/
def modeNormSq (u : ModeVec) : ℝ :=
  (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2

/-- Скалярное произведение k · u в пространстве Фурье -/
def waveDotMode (k : WaveVec) (u : ModeVec) : ℝ :=
  (k 0 : ℝ) * u 0 + (k 1 : ℝ) * u 1 + (k 2 : ℝ) * u 2

/-- Условие соленоидальности (несжимаемости div u = 0) для моды k: k · u_k = 0 -/
def IsDivergenceFreeMode (k : WaveVec) (u : ModeVec) : Prop :=
  waveDotMode k u = 0

/-- Спектральный оператор ротора (амплитуда завихрённости ω_k = k × u_k):
    (k × u)₀ = k₁ u₂ - k₂ u₁, (k × u)₁ = k₂ u₀ - k₀ u₂, (k × u)₂ = k₀ u₁ - k₁ u₀ -/
def spectralCurlMode (k : WaveVec) (u : ModeVec) : ModeVec
  | ⟨0, _⟩ => (k 1 : ℝ) * u 2 - (k 2 : ℝ) * u 1
  | ⟨1, _⟩ => (k 2 : ℝ) * u 0 - (k 0 : ℝ) * u 2
  | ⟨2, _⟩ => (k 0 : ℝ) * u 1 - (k 1 : ℝ) * u 0

-- ============================================================================
-- 2. ТОЖДЕСТВО ЛАГРАНЖА И ОРТОГОНАЛЬНОСТЬ РОТОРА В ПРОСТРАНСТВЕ ФУРЬЕ
-- ============================================================================

/-- ЛЕММА 1 (Автоматическая соленоидальность завихрённости div ω = 0):
    Для любого вектора скорости u_k выполнено k · (k × u_k) = 0 -/
theorem spectral_curl_is_divergence_free (k : WaveVec) (u : ModeVec) :
    IsDivergenceFreeMode k (spectralCurlMode k u) := by
  unfold IsDivergenceFreeMode waveDotMode spectralCurlMode
  dsimp
  ring

/-- ЛЕММА 2 (Точное 3D тождество Лагранжа в пространстве Фурье):

    |k × u|² + (k · u)² = |k|² · |u|² -/
theorem spectral_lagrange_identity (k : WaveVec) (u : ModeVec) :
    modeNormSq (spectralCurlMode k u) + (waveDotMode k u) ^ 2 =
      waveNormSq k * modeNormSq u := by
  unfold modeNormSq spectralCurlMode waveDotMode waveNormSq
  dsimp
  ring

/-- ТЕОРЕМА 1 (Спектральная эквивалентность Планшереля для несжимаемого ротора):
    Если мода скорости соленоидальна (k · u_k = 0), то квадрат амплитуды
    завихрённости строго равен |ω_k|² = |k|² |u_k|² без каких-либо констант потери -/
theorem divergence_free_curl_norm_sq (k : WaveVec) (u : ModeVec)
    (h_div : IsDivergenceFreeMode k u) :
    modeNormSq (spectralCurlMode k u) = waveNormSq k * modeNormSq u := by
  have h_lag := spectral_lagrange_identity k u
  unfold IsDivergenceFreeMode at h_div
  rw [h_div] at h_lag
  linarith
-- ============================================================================
-- 3. СПЕКТРАЛЬНЫЕ СУММЫ ПО КОНЕЧНЫМ МОДАМ: ЭНСТРОФИЯ И ПАЛИНСТРОФИЯ (x ↔ k)
-- ============================================================================

/-- Спектральная энстрофия поля скорости на конечном наборе мод S:
    Ω_spec(S, u) = (1/2) ∑_{k ∈ S} |ω_k|², где ω_k = k × u_k -/
noncomputable def spectralEnstrophyFromVelocity (S : Finset WaveVec) (u : WaveVec → ModeVec) : ℝ :=
  (1 / 2 : ℝ) * ∑ k ∈ S, modeNormSq (spectralCurlMode k (u k))


/-- Спектральная норма градиента скорости ∑_{k ∈ S} |k|² |u_k|² -/
def spectralVelocityGradNormSq (S : Finset WaveVec) (u : WaveVec → ModeVec) : ℝ :=
  ∑ k ∈ S, waveNormSq k * modeNormSq (u k)

/-- Спектральная палинстрофия ∑_{k ∈ S} |k|² |ω_k|² -/
def spectralPalinstrophyFromVelocity (S : Finset WaveVec) (u : WaveVec → ModeVec) : ℝ :=
  ∑ k ∈ S, waveNormSq k * modeNormSq (spectralCurlMode k (u k))

/-- Спектральная H²-норма скорости ∑_{k ∈ S} |k|⁴ |u_k|² -/
def spectralVelocityH2NormSq (S : Finset WaveVec) (u : WaveVec → ModeVec) : ℝ :=
  ∑ k ∈ S, (waveNormSq k) ^ 2 * modeNormSq (u k)

/-- ТЕОРЕМА 2 (Вывод энстрофии и палинстрофии из соленоидального поля скорости на торе):
    Если каждая мода u_k (k ∈ S) удовлетворяет условию несжимаемости k · u_k = 0, то:
    1) 2 Ω_spec(S, u) = ∑_{k ∈ S} |k|² |u_k|² (равенство энстрофии и ‖∇u‖²);
    2) ∑_{k ∈ S} |k|² |ω_k|² = ∑_{k ∈ S} |k|⁴ |u_k|² (равенство палинстрофии и ‖Δu‖²) -/
theorem parseval_enstrophy_and_palinstrophy_from_velocity
    (S : Finset WaveVec) (u : WaveVec → ModeVec)
    (h_div_all : ∀ k ∈ S, IsDivergenceFreeMode k (u k)) :
    2 * spectralEnstrophyFromVelocity S u = spectralVelocityGradNormSq S u ∧
    spectralPalinstrophyFromVelocity S u = spectralVelocityH2NormSq S u := by
  unfold spectralEnstrophyFromVelocity spectralVelocityGradNormSq
    spectralPalinstrophyFromVelocity spectralVelocityH2NormSq
  constructor
  · have h_half : 2 * ((1 / 2 : ℝ) * ∑ k ∈ S, modeNormSq (spectralCurlMode k (u k))) =
        ∑ k ∈ S, modeNormSq (spectralCurlMode k (u k)) := by ring
    rw [h_half]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    exact divergence_free_curl_norm_sq k (u k) (h_div_all k hk)
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [divergence_free_curl_norm_sq k (u k) (h_div_all k hk)]
    ring

-- ============================================================================
-- 4. АНТИВАКУУМНЫЙ СВИДЕТЕЛЬ ДЛЯ СПЕКТРАЛЬНОГО РОТОРА (k = (1, 0, 0), u = (0, 1, 0))
-- ============================================================================

theorem witness_spectral_curl_plancherel :
    let k₀ : WaveVec := fun i => if i = ⟨0, by decide⟩ then 1 else 0
    let u₀ : WaveVec → ModeVec := fun _ i => if i = ⟨1, by decide⟩ then 1 else 0
    IsDivergenceFreeMode k₀ (u₀ k₀) ∧
    2 * spectralEnstrophyFromVelocity {k₀} u₀ = 1 ∧
    spectralPalinstrophyFromVelocity {k₀} u₀ = 1 := by
  intro k₀ u₀
  have h_div : IsDivergenceFreeMode k₀ (u₀ k₀) := by
    unfold IsDivergenceFreeMode waveDotMode
    dsimp [k₀, u₀]
    norm_num
  have h_main := parseval_enstrophy_and_palinstrophy_from_velocity {k₀} u₀
    (by intro k hk; rw [Finset.mem_singleton] at hk; subst hk; exact h_div)
  have h_grad : spectralVelocityGradNormSq {k₀} u₀ = 1 := by
    unfold spectralVelocityGradNormSq waveNormSq modeNormSq
    rw [Finset.sum_singleton]
    dsimp [k₀, u₀]
    norm_num
  have h_h2 : spectralVelocityH2NormSq {k₀} u₀ = 1 := by
    unfold spectralVelocityH2NormSq waveNormSq modeNormSq
    rw [Finset.sum_singleton]
    dsimp [k₀, u₀]
    norm_num
  refine ⟨h_div, ?_, ?_⟩
  · rw [h_main.1, h_grad]
  · rw [h_main.2, h_h2]

end NavierStokesSpectralCurl
