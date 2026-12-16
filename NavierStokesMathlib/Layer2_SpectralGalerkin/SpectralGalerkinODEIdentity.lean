import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import NavierStokesMathlib.Layer2_SpectralGalerkin.LerayAndPoisson.FourierSobolevCube

open Real BigOperators
open NavierStokesFourierSobolev

namespace NavierStokesSpectralODEIdentity

-- ============================================================================
-- 1. КИНЕТИЧЕСКАЯ ЭНЕРГИЯ, ДИССИПАЦИЯ И ОРТОГОНАЛЬНОСТЬ ДАВЛЕНИЯ В ФУРЬЕ
-- ============================================================================

/-- Квадрат евклидовой нормы волнового вектора k = (k₀, k₁, k₂) ∈ ℤ³ -/
def kNormSq (k : Lattice3) : ℝ :=
  (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2

/-- Условие бездивергентности в пространстве Фурье: k · û(k) = 0 для всех волновых векторов k -/
def IsFourierDivergenceFree (u_hat : Lattice3 → Fin 3 → ℝ) : Prop :=
  ∀ k : Lattice3, (k 0 : ℝ) * u_hat k 0 + (k 1 : ℝ) * u_hat k 1 + (k 2 : ℝ) * u_hat k 2 = 0

/-- Кинетическая энергия конечной галёркинской суммы мод на множестве S_N ⊂ ℤ³:
    E_N(t) = (1/2) ∑_{k ∈ S_N} ∑_{i=0}^2 |û_N(t, k, i)|² -/
noncomputable def galerkinKineticEnergy (S_N : Finset Lattice3)
    (u_hat : ℝ → Lattice3 → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k ∈ S_N, ∑ i : Fin 3, (u_hat t k i) ^ 2

/-- Классическая линейная вязкая диссипация конечной галёркинской суммы:
    D_lin,N(t) = ν ∑_{k ∈ S_N} |k|² ∑_{i=0}^2 |û_N(t, k, i)|² -/
def galerkinLinearDissipation (nu : ℝ) (S_N : Finset Lattice3)
    (u_hat : ℝ → Lattice3 → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  nu * ∑ k ∈ S_N, kNormSq k * (∑ i : Fin 3, (u_hat t k i) ^ 2)

/-- Кососимметричность конвективного переноса B_N(û, û):
    ∑_{k ∈ S_N} ⟨û_N(t, k), B_N(t, k)⟩ = 0 -/
def IsSkewSymmetricConvection (S_N : Finset Lattice3)
    (u_hat conv_hat : ℝ → Lattice3 → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ, ∑ k ∈ S_N, ∑ i : Fin 3, u_hat t k i * conv_hat t k i = 0

/-- ЛЕММА 1 (Ортогональность градиента давления бездивергентному полю в Фурье):
    Из условия бездивергентности `k · û(t, k) = 0` строго следует зануление вклада
    градиента давления `k_i · p̂(t, k)` в баланс кинетической энергии:
      ∑_{k ∈ S_N} ∑_{i=0}^2 û_N(t, k, i) · (k_i · p̂_N(t, k)) = 0 -/
lemma pressure_orthogonal_to_divergence_free
    (S_N : Finset Lattice3)
    (u_hat : Lattice3 → Fin 3 → ℝ) (p_hat : Lattice3 → ℝ)
    (h_div_free : IsFourierDivergenceFree u_hat) :
    (∑ k ∈ S_N, ∑ i : Fin 3, u_hat k i * ((k i : ℝ) * p_hat k)) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  rw [Fin.sum_univ_three]
  have hk := h_div_free k
  calc u_hat k 0 * ((k 0 : ℝ) * p_hat k) +
       u_hat k 1 * ((k 1 : ℝ) * p_hat k) +
       u_hat k 2 * ((k 2 : ℝ) * p_hat k)
    _ = ((k 0 : ℝ) * u_hat k 0 + (k 1 : ℝ) * u_hat k 1 + (k 2 : ℝ) * u_hat k 2) * p_hat k := by ring
    _ = 0 * p_hat k := by rw [hk]
    _ = 0 := zero_mul _

-- ============================================================================
-- 2. ВЫВОД ЭНЕРГЕТИЧЕСКОГО ТОЖДЕСТВА ИЗ МОДОВЫХ ГАЛЁРКИНСКИХ ОДУ
-- ============================================================================

/-- ТЕОРЕМА 1 (Вывод производной конечной кинетической энергии из модовых ОДУ):
    Если коэффициенты Фурье û_N(t, k, i) удовлетворяют явной системе галёркинских ОДУ
      d/dt û_N(t, k, i) = -ν |k|² û_N(t, k, i) + B_hat(t, k, i) - k_i p̂(t, k) - D_conf_hat(t, k, i),
    то производная кинетической энергии E_N(t) равна сумме линейной диссипации,
    конформно-планковской диссипации, конвективного переноса и работы давления -/
theorem derive_galerkin_energy_deriv_from_modes
    (nu : ℝ) (S_N : Finset Lattice3)
    (u_hat conv_hat conf_diss_hat : ℝ → Lattice3 → Fin 3 → ℝ)
    (p_hat : ℝ → Lattice3 → ℝ) (t : ℝ)
    (h_mode_ode : ∀ (k : Lattice3) (i : Fin 3),
      HasDerivAt (fun τ ↦ u_hat τ k i)
        (-nu * kNormSq k * u_hat t k i + conv_hat t k i - (k i : ℝ) * p_hat t k - conf_diss_hat t k i) t) :
    HasDerivAt (galerkinKineticEnergy S_N u_hat)
      (-galerkinLinearDissipation nu S_N u_hat t
       + (∑ k ∈ S_N, ∑ i : Fin 3, u_hat t k i * conv_hat t k i)
       - (∑ k ∈ S_N, ∑ i : Fin 3, u_hat t k i * ((k i : ℝ) * p_hat t k))
       - (∑ k ∈ S_N, ∑ i : Fin 3, u_hat t k i * conf_diss_hat t k i)) t := by
  unfold galerkinKineticEnergy galerkinLinearDissipation
  have h_sq_deriv : ∀ (k : Lattice3) (i : Fin 3),
      HasDerivAt (fun τ ↦ (u_hat τ k i) ^ 2)
        (2 * u_hat t k i * (-nu * kNormSq k * u_hat t k i + conv_hat t k i -
          (k i : ℝ) * p_hat t k - conf_diss_hat t k i)) t := by
    intro k i
    have h1 := (h_mode_ode k i).pow 2
    exact h1.congr_deriv (by ring)
  have h_inner_sum : ∀ k ∈ S_N,
      HasDerivAt (fun τ ↦ ∑ i : Fin 3, (u_hat τ k i) ^ 2)
        (∑ i : Fin 3, 2 * u_hat t k i *
          (-nu * kNormSq k * u_hat t k i + conv_hat t k i -
           (k i : ℝ) * p_hat t k - conf_diss_hat t k i)) t := by
    intro k _
    exact HasDerivAt.fun_sum (fun i _ ↦ h_sq_deriv k i)
  have h_outer_sum :
      HasDerivAt (fun τ ↦ ∑ k ∈ S_N, ∑ i : Fin 3, (u_hat τ k i) ^ 2)
        (∑ k ∈ S_N, ∑ i : Fin 3, 2 * u_hat t k i *
          (-nu * kNormSq k * u_hat t k i + conv_hat t k i -
           (k i : ℝ) * p_hat t k - conf_diss_hat t k i)) t :=
    HasDerivAt.fun_sum (fun k hk ↦ h_inner_sum k hk)
  have h_scaled := h_outer_sum.const_mul (1 / 2 : ℝ)
  refine h_scaled.congr_deriv ?_
  have h_lhs :
      1 / 2 * ∑ k ∈ S_N, ∑ i : Fin 3,
        2 * u_hat t k i * (-nu * kNormSq k * u_hat t k i + conv_hat t k i -
          (k i : ℝ) * p_hat t k - conf_diss_hat t k i) =
      ∑ k ∈ S_N, ∑ i : Fin 3,
        (-nu * kNormSq k * (u_hat t k i) ^ 2 +
         u_hat t k i * conv_hat t k i -
         u_hat t k i * ((k i : ℝ) * p_hat t k) -
         u_hat t k i * conf_diss_hat t k i) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro i _
    ring
  rw [h_lhs]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  congr 1
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro i _
  ring

/-- ТЕОРЕМА 2 (Точное энергетическое тождество `h_ode_energy` из модовых ОДУ и бездивергентности):
    При бездивергентности поля `k · û(t, k) = 0` (которая обнуляет вклад давления)
    и кососимметричности конвективного переноса (∑ ⟨û_N, B_hat⟩ = 0)
    производная E'_N(t) удовлетворяет точному энергетическому тождеству
      E'_N(t) + D_tot,N(t) = 0,
    полностью снимая постулат `h_ode_energy` в `ConstructiveGalerkinODESystem` -/
theorem galerkin_energy_ode_identity_from_modes
    (nu : ℝ) (S_N : Finset Lattice3)
    (u_hat conv_hat conf_diss_hat : ℝ → Lattice3 → Fin 3 → ℝ)
    (p_hat : ℝ → Lattice3 → ℝ) (t : ℝ)
    (h_div_free : IsFourierDivergenceFree (u_hat t))
    (h_skew : IsSkewSymmetricConvection S_N u_hat conv_hat)
    (h_mode_ode : ∀ (k : Lattice3) (i : Fin 3),
      HasDerivAt (fun τ ↦ u_hat τ k i)
        (-nu * kNormSq k * u_hat t k i + conv_hat t k i - (k i : ℝ) * p_hat t k - conf_diss_hat t k i) t) :
    let D_tot := galerkinLinearDissipation nu S_N u_hat t +
      (∑ k ∈ S_N, ∑ i : Fin 3, u_hat t k i * conf_diss_hat t k i)
    HasDerivAt (galerkinKineticEnergy S_N u_hat) (-D_tot) t := by
  dsimp only
  have h_raw := derive_galerkin_energy_deriv_from_modes nu S_N u_hat conv_hat conf_diss_hat p_hat t h_mode_ode
  have h_press := pressure_orthogonal_to_divergence_free S_N (u_hat t) (p_hat t) h_div_free
  rw [h_skew t, h_press] at h_raw
  exact h_raw.congr_deriv (by ring)

-- ============================================================================
-- 3. НЕТРИВИАЛЬНЫЙ АНТИВАКУУМНЫЙ СВИДЕТЕЛЬ (ANTI-VACUITY WITNESS)
-- ============================================================================

/-- ЯВНЫЙ КОНСТРУКТИВНЫЙ СВИДЕТЕЛЬ МОДОВЫХ ГАЛЁРКИНСКИХ ОДУ:
    На моде k₀ = (1, 0, 0) для бездивергентного поля û(t, k₀) = (0, e⁻ᵗ, 0) при ν = 1
    энергия равна E_N(t) = (1/2) e⁻²ᵗ > 0, диссипация D_tot(t) = e⁻²ᵗ > 0,
    и энергетическое тождество dE_N/dt = -D_tot выполняется точно без `sorry` -/
theorem witness_spectral_galerkin_ode :
    ∃ (S_N : Finset Lattice3)
      (u_hat conv_hat conf_diss_hat : ℝ → Lattice3 → Fin 3 → ℝ)
      (p_hat : ℝ → Lattice3 → ℝ),
      IsFourierDivergenceFree (u_hat 0) ∧
      IsSkewSymmetricConvection S_N u_hat conv_hat ∧
      (∀ (k : Lattice3) (i : Fin 3),
        HasDerivAt (fun τ ↦ u_hat τ k i)
          (-1 * kNormSq k * u_hat 0 k i + conv_hat 0 k i - (k i : ℝ) * p_hat 0 k - conf_diss_hat 0 k i) 0) ∧
      galerkinKineticEnergy S_N u_hat 0 = 1 / 2 ∧
      HasDerivAt (galerkinKineticEnergy S_N u_hat) (-1) 0 := by

  let k0 : Lattice3 := ![1, 0, 0]
  let S_N : Finset Lattice3 := {k0}
  let u_hat : ℝ → Lattice3 → Fin 3 → ℝ :=
    fun t k i ↦ if k = k0 ∧ i = 1 then Real.exp (-t) else 0
  let conv_hat : ℝ → Lattice3 → Fin 3 → ℝ := fun _ _ _ ↦ 0
  let conf_diss_hat : ℝ → Lattice3 → Fin 3 → ℝ := fun _ _ _ ↦ 0
  let p_hat : ℝ → Lattice3 → ℝ := fun _ _ ↦ 0
  have h_div : ∀ t : ℝ, IsFourierDivergenceFree (u_hat t) := by
    intro t k
    by_cases hk : k = k0
    · subst hk
      simp [u_hat, k0]
    · simp [u_hat, hk]
  have h_skew : IsSkewSymmetricConvection S_N u_hat conv_hat := by
    intro t
    simp [conv_hat]
  have h_ode : ∀ (k : Lattice3) (i : Fin 3),
      HasDerivAt (fun τ ↦ u_hat τ k i)
        (-1 * kNormSq k * u_hat 0 k i + conv_hat 0 k i - (k i : ℝ) * p_hat 0 k - conf_diss_hat 0 k i) 0 := by
    intro k i
    by_cases hki : k = k0 ∧ i = 1
    · rcases hki with ⟨rfl, rfl⟩
      have h_fn : (fun τ ↦ u_hat τ k0 1) = (fun τ ↦ Real.exp (-τ)) := by
        ext τ; simp [u_hat]
      rw [h_fn]
      have h_exp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (Real.exp (-0) * (-1)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).neg).exp
      have hk_sq : kNormSq k0 = 1 := by unfold kNormSq; simp [k0]
      refine h_exp.congr_deriv ?_
      simp [u_hat, conv_hat, conf_diss_hat, p_hat, hk_sq]
    · have h_fn : (fun τ ↦ u_hat τ k i) = (fun _ ↦ (0 : ℝ)) := by
        ext τ; simp [u_hat, hki]
      rw [h_fn]
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_deriv ?_
      simp [u_hat, conv_hat, conf_diss_hat, p_hat, hki]
  have h_card1 : ({x : Fin 3 | x = 1} : Finset (Fin 3)).card = 1 := by decide
  have h_E0 : galerkinKineticEnergy S_N u_hat 0 = 1 / 2 := by
    unfold galerkinKineticEnergy
    simp [S_N, u_hat, h_card1]
  have h_main := galerkin_energy_ode_identity_from_modes 1 S_N u_hat conv_hat conf_diss_hat p_hat 0
    (h_div 0) h_skew h_ode
  have h_D0 : galerkinLinearDissipation 1 S_N u_hat 0 +
      (∑ k ∈ S_N, ∑ i : Fin 3, u_hat 0 k i * conf_diss_hat 0 k i) = 1 := by
    unfold galerkinLinearDissipation kNormSq
    simp [S_N, u_hat, conf_diss_hat, k0, h_card1]
  rw [h_D0] at h_main
  exact ⟨S_N, u_hat, conv_hat, conf_diss_hat, p_hat, h_div 0, h_skew, h_ode, h_E0, h_main⟩


end NavierStokesSpectralODEIdentity

#print axioms NavierStokesSpectralODEIdentity.pressure_orthogonal_to_divergence_free
#print axioms NavierStokesSpectralODEIdentity.derive_galerkin_energy_deriv_from_modes
#print axioms NavierStokesSpectralODEIdentity.galerkin_energy_ode_identity_from_modes
#print axioms NavierStokesSpectralODEIdentity.witness_spectral_galerkin_ode
