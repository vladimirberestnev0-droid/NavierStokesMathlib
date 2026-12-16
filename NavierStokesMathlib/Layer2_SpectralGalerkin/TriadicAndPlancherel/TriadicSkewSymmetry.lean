import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import NavierStokesMathlib.Layer2_SpectralGalerkin.TriadicAndPlancherel.SpectralCurlPlancherel

namespace NavierStokesTriadicSkew

open NavierStokesSpectralCurl

-- ============================================================================
-- 1. ТРИАДНОЕ ВЗАИМОДЕЙСТВИЕ В ПРОСТРАНСТВЕ ФУРЬЕ И ЗАКОН СОХРАНЕНИЯ ЭНСТРОФИИ
-- ============================================================================

def modeInner (a b : ModeVec) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

lemma modeInner_symm (a b : ModeVec) : modeInner a b = modeInner b a := by
  unfold modeInner
  ring

def IsResonantTriad (k p q : WaveVec) : Prop :=
  ∀ i : Fin 3, k i + p i + q i = 0

def triadicAdvectionKernel (p : WaveVec) (u_q ω_k ω_p : ModeVec) : ℝ :=
  waveDotMode p u_q * modeInner ω_k ω_p

theorem triad_wave_dot_antisymm
    (k p q : WaveVec) (u_q : ModeVec)
    (h_triad : IsResonantTriad k p q)
    (h_div_q : IsDivergenceFreeMode q u_q) :
    waveDotMode p u_q = -waveDotMode k u_q := by
  unfold IsResonantTriad at h_triad
  unfold IsDivergenceFreeMode at h_div_q
  unfold waveDotMode at h_div_q ⊢
  have h0 : (k 0 : ℝ) + (p 0 : ℝ) + (q 0 : ℝ) = 0 := by exact_mod_cast h_triad ⟨0, by decide⟩
  have h1 : (k 1 : ℝ) + (p 1 : ℝ) + (q 1 : ℝ) = 0 := by exact_mod_cast h_triad ⟨1, by decide⟩
  have h2 : (k 2 : ℝ) + (p 2 : ℝ) + (q 2 : ℝ) = 0 := by exact_mod_cast h_triad ⟨2, by decide⟩
  have h_sum : ((k 0 : ℝ) + (p 0 : ℝ) + (q 0 : ℝ)) * u_q 0 +
               ((k 1 : ℝ) + (p 1 : ℝ) + (q 1 : ℝ)) * u_q 1 +
               ((k 2 : ℝ) + (p 2 : ℝ) + (q 2 : ℝ)) * u_q 2 = 0 := by
    rw [h0, h1, h2]
    ring
  linarith

theorem triadic_advection_pairwise_cancellation
    (k p q : WaveVec) (u_q ω_k ω_p : ModeVec)
    (h_triad : IsResonantTriad k p q)
    (h_div_q : IsDivergenceFreeMode q u_q) :
    triadicAdvectionKernel p u_q ω_k ω_p +
    triadicAdvectionKernel k u_q ω_p ω_k = 0 := by
  unfold triadicAdvectionKernel
  rw [triad_wave_dot_antisymm k p q u_q h_triad h_div_q, modeInner_symm ω_p ω_k]
  ring

theorem global_advection_skew_symmetry_vanishing
    (Γ : Finset (WaveVec × WaveVec × WaveVec))
    (u ω : WaveVec → ModeVec)
    (h_resonant : ∀ t ∈ Γ, IsResonantTriad t.1 t.2.1 t.2.2)
    (h_div : ∀ t ∈ Γ, IsDivergenceFreeMode t.2.2 (u t.2.2))
    (h_symm_closed : ∀ t ∈ Γ, (t.2.1, t.1, t.2.2) ∈ Γ) :
    ∑ t ∈ Γ, triadicAdvectionKernel t.2.1 (u t.2.2) (ω t.1) (ω t.2.1) = 0 := by
  have h_relabel :
      ∑ t ∈ Γ, triadicAdvectionKernel t.2.1 (u t.2.2) (ω t.1) (ω t.2.1) =
      ∑ t ∈ Γ, triadicAdvectionKernel t.1 (u t.2.2) (ω t.2.1) (ω t.1) := by
    refine Finset.sum_bij (fun t _ => (t.2.1, t.1, t.2.2)) ?_ ?_ ?_ ?_
    · intro t ht; exact h_symm_closed t ht
    · intro t₁ _ t₂ _ h_eq
      rcases t₁ with ⟨k₁, p₁, q₁⟩
      rcases t₂ with ⟨k₂, p₂, q₂⟩
      simp only [Prod.mk.injEq] at h_eq
      rcases h_eq with ⟨hp, hk, hq⟩
      subst hp; subst hk; subst hq; rfl
    · intro t ht
      refine ⟨(t.2.1, t.1, t.2.2), h_symm_closed t ht, ?_⟩
      rcases t with ⟨k, p, q⟩
      rfl
    · intro t _; rfl
  have h_sum_twice :
      (∑ t ∈ Γ, triadicAdvectionKernel t.2.1 (u t.2.2) (ω t.1) (ω t.2.1)) +
      (∑ t ∈ Γ, triadicAdvectionKernel t.2.1 (u t.2.2) (ω t.1) (ω t.2.1)) = 0 := by
    conv_lhs => rhs; rw [h_relabel]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun t ht => ?_)
    exact triadic_advection_pairwise_cancellation t.1 t.2.1 t.2.2 (u t.2.2) (ω t.1) (ω t.2.1)
      (h_resonant t ht) (h_div t ht)
  linarith

-- ============================================================================
-- 2. АНТИВАКУУМНЫЙ СВИДЕТЕЛЬ ДЛЯ СИММЕТРИЧНОЙ РЕЗОНАНСНОЙ ТРИАДЫ
-- ============================================================================

theorem witness_triadic_skew_symmetry :
    let k₀ : WaveVec := fun i => if i = ⟨0, by decide⟩ then 1 else 0
    let p₀ : WaveVec := fun i => if i = ⟨0, by decide⟩ then -1 else 0
    let q₀ : WaveVec := fun _ => 0
    let u₀ : WaveVec → ModeVec := fun _ i => if i = ⟨1, by decide⟩ then 2 else 0
    let ω₀ : WaveVec → ModeVec := fun _ i => if i = ⟨2, by decide⟩ then 3 else 0
    let Γ : Finset (WaveVec × WaveVec × WaveVec) := {(k₀, p₀, q₀), (p₀, k₀, q₀)}
    ∑ t ∈ Γ, triadicAdvectionKernel t.2.1 (u₀ t.2.2) (ω₀ t.1) (ω₀ t.2.1) = 0 := by
  intro k₀ p₀ q₀ u₀ ω₀ Γ
  refine global_advection_skew_symmetry_vanishing Γ u₀ ω₀ ?_ ?_ ?_
  · intro t ht i
    simp only [Γ, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> (fin_cases i <;> simp [k₀, p₀, q₀])
  · intro t ht
    simp only [Γ, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> (unfold IsDivergenceFreeMode waveDotMode; simp [q₀, u₀])
  · intro t ht
    simp only [Γ, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · simp [Γ]
    · simp [Γ]

end NavierStokesTriadicSkew
