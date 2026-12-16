import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import NavierStokesMathlib.Layer2_SpectralGalerkin.GalerkinODEs.GalerkinLimitN

open Real Set Filter Topology
open NavierStokesFourierSobolev NavierStokesGalerkinLimit

namespace NavierStokesCantorGalerkin

-- ============================================================================
-- 1. ДИАГОНАЛЬНЫЙ ПРОЦЕСС КАНТОРА НА СЧЁТНОЙ РЕШЁТКЕ ℤ³ × ℚ (ТЕОРЕМА ТИХОНОВА)
-- ============================================================================

/-- ТЕОРЕМА 1 (Единая диагональная подпоследовательность Кантора по всем модам k ∈ ℤ³
    и всем рациональным моментам времени q ∈ ℚ):
    Если последовательность галёркинских приближений ω̂_N(q, k) равномерно по N
    ограничена в каждой координате (|ω̂_N(q, k)| ≤ M_env(k, q)), то по теореме Тихонова
    для счётного произведения компактных отрезков (FirstCountableTopology) существует
    ОДНА ОБЩАЯ строго возрастающая подпоследовательность φ : ℕ → ℕ и единое
    предельное поле ω̂_lim : ℚ → Lattice3 → ℝ такие, что для ВСЕХ k ∈ ℤ³ и ВСЕХ q ∈ ℚ
    одновременно выполняется:
      ω̂_{φ(j)}(q, k) → ω̂_lim(q, k) при j → ∞ -/
theorem cantor_diagonal_simultaneous_subseq
    (omega_hat : ℕ → ℚ → Lattice3 → ℝ)
    (M_env : Lattice3 → ℚ → ℝ)
    (h_bound : ∀ (N : ℕ) (k : Lattice3) (q : ℚ), |omega_hat N q k| ≤ M_env k q) :
    ∃ (omega_lim : ℚ → Lattice3 → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ∀ (k : Lattice3) (q : ℚ),
        Tendsto (fun j ↦ omega_hat (φ j) q k) atTop (nhds (omega_lim q k)) := by
  -- Рассматриваем счётный тип индексов p = (k, q) : Lattice3 × ℚ
  let K_prod : Set (Lattice3 × ℚ → ℝ) :=
    Set.pi univ (fun p ↦ Icc (-M_env p.1 p.2) (M_env p.1 p.2))
  -- По теореме Тихонова произведение компактных отрезков компактно
  have hK_compact : IsCompact K_prod :=
    isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  -- Отображаем последовательность N ↦ ω̂_N в пространство функций (Lattice3 × ℚ → ℝ)
  let seq_prod : ℕ → (Lattice3 × ℚ → ℝ) :=
    fun N p ↦ omega_hat N p.2 p.1
  have h_mem : ∀ N : ℕ, seq_prod N ∈ K_prod := by
    intro N p _
    exact abs_le.mp (h_bound N p.1 p.2)
  -- Поскольку Lattice3 × ℚ счётен, пространство произведений удовлетворяет первой аксиоме счётности,
  -- и компактность даёт единую сходящуюся подпоследовательность φ : ℕ → ℕ (диагональ Кантора)
  obtain ⟨f_lim, _, φ, hφ_mono, hφ_tendsto⟩ := hK_compact.tendsto_subseq h_mem
  refine ⟨fun q k ↦ f_lim (k, q), φ, hφ_mono, ?_⟩
  intro k q
  -- Проекция из произведения в координату (k, q) непрерывна
  have h_proj := (continuous_apply (k, q)).continuousAt.tendsto.comp hφ_tendsto
  exact h_proj

-- ============================================================================
-- 2. СОХРАНЕНИЕ ГЛОБАЛЬНОЙ СОБОЛЕВСКОЙ H^m-ОЦЕНКИ В ЕДИНОМ ДИАГОНАЛЬНОМ ПРЕДЕЛЕ
-- ============================================================================

/-- ТЕОРЕМА 2 (Глобальная H^m-регулярность единого диагонального предела на всех (k, q)):
    Вдоль единой диагональной подпоследовательности φ : ℕ → ℕ из Теоремы 1
    предельное поле ω̂_lim(q, k) наследует равномерную соболевскую H^m-оценку
    на любом конечном наборе мод S ⊂ ℤ³ и в любой рациональный момент q ∈ ℚ ∩ [0, T],
    а также наследует липшицеву непрерывность по времени с константой M_mode(k) -/
theorem cantor_limit_global_hm_and_lipschitz
    (omega_hat : ℕ → ℝ → Lattice3 → ℝ)
    (domega_hat : ℕ → ℝ → Lattice3 → ℝ)
    (T : ℝ) (hT : 0 < T)
    (M_mode : Lattice3 → ℝ) (M_env : Lattice3 → ℚ → ℝ)
    (m : ℕ) (B_m : ℝ)
    (h_deriv : ∀ (N : ℕ) (k : Lattice3) (t : ℝ), t ∈ Icc 0 T →
      HasDerivAt (fun τ ↦ omega_hat N τ k) (domega_hat N t k) t)
    (h_dbound : ∀ (N : ℕ) (k : Lattice3) (t : ℝ), t ∈ Icc 0 T →

      |domega_hat N t k| ≤ M_mode k)
    (h_env : ∀ (N : ℕ) (k : Lattice3) (q : ℚ), (q : ℝ) ∈ Icc 0 T →

      |omega_hat N (q : ℝ) k| ≤ M_env k q)
    (h_unif_hm : ∀ (N : ℕ) (q : ℚ) (S : Finset Lattice3), (q : ℝ) ∈ Icc 0 T →
      (∑ k ∈ S, sobolevWeight m k * (omega_hat N (q : ℝ) k) ^ 2) ≤ B_m) :
    ∃ (omega_lim : ℚ → Lattice3 → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      -- 1) Одновременная сходимость на всех k ∈ ℤ³ и всех рациональных q ∈ ℚ ∩ [0, T]
      (∀ (k : Lattice3) (q : ℚ), (q : ℝ) ∈ Icc 0 T →
        Tendsto (fun j ↦ omega_hat (φ j) (q : ℝ) k) atTop (nhds (omega_lim q k))) ∧
      -- 2) Глобальная соболевская H^m-оценка для единого предела на любом конечном S
      (∀ (q : ℚ) (S : Finset Lattice3), (q : ℝ) ∈ Icc 0 T →
        (∑ k ∈ S, sobolevWeight m k * (omega_lim q k) ^ 2) ≤ B_m) ∧
      -- 3) Липшицева непрерывность предельного поля по рациональному времени
      (∀ (k : Lattice3) (q1 q2 : ℚ), (q1 : ℝ) ∈ Icc 0 T → (q2 : ℝ) ∈ Icc 0 T →

        |omega_lim q2 k - omega_lim q1 k| ≤ M_mode k * |(q2 : ℝ) - (q1 : ℝ)|) := by
  -- Обрезаем последовательность вне [0, T] нулём, чтобы применить Теорему 1 на всём ℚ
  let w_trunc : ℕ → ℚ → Lattice3 → ℝ :=
    fun N q k ↦ if (q : ℝ) ∈ Icc 0 T then omega_hat N (q : ℝ) k else 0
  let M_trunc : Lattice3 → ℚ → ℝ :=
    fun k q ↦ if (q : ℝ) ∈ Icc 0 T then M_env k q else 0
  have h_trunc_bound : ∀ (N : ℕ) (k : Lattice3) (q : ℚ), |w_trunc N q k| ≤ M_trunc k q := by
    intro N k q
    dsimp [w_trunc, M_trunc]
    split_ifs with hq
    · exact h_env N k q hq
    · simp
  obtain ⟨omega_lim, φ, hφ_mono, hφ_conv⟩ :=
    cantor_diagonal_simultaneous_subseq w_trunc M_trunc h_trunc_bound
  have h_conv_on : ∀ (k : Lattice3) (q : ℚ), (q : ℝ) ∈ Icc 0 T →
      Tendsto (fun j ↦ omega_hat (φ j) (q : ℝ) k) atTop (nhds (omega_lim q k)) := by
    intro k q hq
    have h1 := hφ_conv k q
    have h_eq : (fun j ↦ w_trunc (φ j) q k) = (fun j ↦ omega_hat (φ j) (q : ℝ) k) := by
      ext j
      dsimp [w_trunc]
      rw [if_pos hq]
    rwa [h_eq] at h1
  have h_hm_lim : ∀ (q : ℚ) (S : Finset Lattice3), (q : ℝ) ∈ Icc 0 T →
      (∑ k ∈ S, sobolevWeight m k * (omega_lim q k) ^ 2) ≤ B_m := by
    intro q S hq
    exact galerkin_limit_preserves_sobolev_bound
      (fun j k ↦ omega_hat (φ j) (q : ℝ) k) (omega_lim q) m B_m
      (fun k ↦ h_conv_on k q hq)
      (fun j S' ↦ h_unif_hm (φ j) q S' hq) S
  have h_lip_lim : ∀ (k : Lattice3) (q1 q2 : ℚ), (q1 : ℝ) ∈ Icc 0 T → (q2 : ℝ) ∈ Icc 0 T →

      |omega_lim q2 k - omega_lim q1 k| ≤ M_mode k * |(q2 : ℝ) - (q1 : ℝ)| := by
    intro k q1 q2 hq1 hq2
    have h_diff_tendsto :
        Tendsto (fun j ↦ |omega_hat (φ j) (q2 : ℝ) k - omega_hat (φ j) (q1 : ℝ) k|)
          atTop (nhds |omega_lim q2 k - omega_lim q1 k|) :=
      ((h_conv_on k q2 hq2).sub (h_conv_on k q1 hq1)).abs
    refine le_of_tendsto' h_diff_tendsto (fun j ↦ ?_)
    exact galerkin_mode_equicontinuous omega_hat domega_hat T hT M_mode
      h_deriv h_dbound (φ j) k (q1 : ℝ) (q2 : ℝ) hq1 hq2
  exact ⟨omega_lim, φ, hφ_mono, h_conv_on, h_hm_lim, h_lip_lim⟩

end NavierStokesCantorGalerkin

#print axioms NavierStokesCantorGalerkin.cantor_diagonal_simultaneous_subseq
#print axioms NavierStokesCantorGalerkin.cantor_limit_global_hm_and_lipschitz
