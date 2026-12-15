import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import NavierStokesMathlib.Layer2_SpectralGalerkin.FourierSobolevCube

open Real BigOperators
open NavierStokesFourierSobolev

namespace NavierStokesSpectralODEIdentity

/-- Квадрат евклидовой нормы волнового вектора k = (k₀, k₁, k₂) ∈ ℤ³ -/
def kNormSq (k : Lattice3) : ℝ :=
  (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2

/-- Проекция Лере в пространстве Фурье: k · û(k) = 0 для всех волновых векторов k -/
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

/-- Кососимметричность проекции нелинейного переноса B_N(û, û) и градиента давления:
    ∑_{k ∈ S_N} ⟨û_N(t, k), B_N(t, k) - i k p̂_N(t, k)⟩ = 0 -/
def IsSkewSymmetricGalerkinNonlinearity (S_N : Finset Lattice3)
    (u_hat nonlin_hat : ℝ → Lattice3 → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ, ∑ k ∈ S_N, ∑ i : Fin 3, u_hat t k i * nonlin_hat t k i = 0

/-- ТЕОРЕМА 1 (Вывод производной конечной кинетической энергии из модовых ОДУ):
    Если коэффициенты Фурье û_N(t, k, i) удовлетворяют явной системе галёркинских ОДУ
      d/dt û_N(t, k, i) = -ν |k|² û_N(t, k, i) + N_hat(t, k, i) - D_conf_hat(t, k, i),
    то производная кинетической энергии E_N(t) равна сумме линейной диссипации,
    конформно-планковской диссипации и нелинейного переноса -/
theorem derive_galerkin_energy_deriv_from_modes
    (nu : ℝ) (S_N : Finset Lattice3)
    (u_hat nonlin_hat conf_diss_hat : ℝ → Lattice3 → Fin 3 → ℝ) (t : ℝ)
    (h_mode_ode : ∀ (k : Lattice3) (i : Fin 3),
      HasDerivAt (fun τ ↦ u_hat τ k i)
        (-nu * kNormSq k * u_hat t k i + nonlin_hat t k i - conf_diss_hat t k i) t) :
    HasDerivAt (galerkinKineticEnergy S_N u_hat)
      (-galerkinLinearDissipation nu S_N u_hat t
       + (∑ k ∈ S_N, ∑ i : Fin 3, u_hat t k i * nonlin_hat t k i)
       - (∑ k ∈ S_N, ∑ i : Fin 3, u_hat t k i * conf_diss_hat t k i)) t := by
  unfold galerkinKineticEnergy galerkinLinearDissipation
  have h_sq_deriv : ∀ (k : Lattice3) (i : Fin 3),
      HasDerivAt (fun τ ↦ (u_hat τ k i) ^ 2)
        (2 * u_hat t k i * (-nu * kNormSq k * u_hat t k i + nonlin_hat t k i - conf_diss_hat t k i)) t := by
    intro k i
    have h1 := (h_mode_ode k i).pow 2
    convert h1 using 1
    ring
  have h_inner_sum : ∀ k ∈ S_N,
      HasDerivAt (fun τ ↦ ∑ i : Fin 3, (u_hat τ k i) ^ 2)
        (∑ i : Fin 3, 2 * u_hat t k i *
          (-nu * kNormSq k * u_hat t k i + nonlin_hat t k i - conf_diss_hat t k i)) t := by
    intro k _
    exact HasDerivAt.fun_sum (fun i _ ↦ h_sq_deriv k i)
  have h_outer_sum :
      HasDerivAt (fun τ ↦ ∑ k ∈ S_N, ∑ i : Fin 3, (u_hat τ k i) ^ 2)
        (∑ k ∈ S_N, ∑ i : Fin 3, 2 * u_hat t k i *
          (-nu * kNormSq k * u_hat t k i + nonlin_hat t k i - conf_diss_hat t k i)) t :=
    HasDerivAt.fun_sum (fun k hk ↦ h_inner_sum k hk)
  have h_scaled := h_outer_sum.const_mul (1 / 2 : ℝ)
  refine h_scaled.congr_deriv ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro i _
  ring


/-- ТЕОРЕМА 2 (Точное энергетическое тождество `h_ode_energy` как следствие модовых ОДУ):
    При кососимметричности проекции Лере — нелинейности (∑ ⟨û_N, N_hat⟩ = 0)
    производная E'_N(t) удовлетворяет точному энергетическому тождеству
      E'_N(t) + D_tot,N(t) = 0,
    полностью снимая постулат `h_ode_energy` в `ConstructiveGalerkinODESystem` -/
theorem galerkin_energy_ode_identity_from_skew_nonlinearity
    (nu : ℝ) (S_N : Finset Lattice3)
    (u_hat nonlin_hat conf_diss_hat : ℝ → Lattice3 → Fin 3 → ℝ) (t : ℝ)
    (h_div_free : IsFourierDivergenceFree (u_hat t))
    (h_skew : IsSkewSymmetricGalerkinNonlinearity S_N u_hat nonlin_hat)
    (h_mode_ode : ∀ (k : Lattice3) (i : Fin 3),
      HasDerivAt (fun τ ↦ u_hat τ k i)
        (-nu * kNormSq k * u_hat t k i + nonlin_hat t k i - conf_diss_hat t k i) t) :
    let D_tot := galerkinLinearDissipation nu S_N u_hat t +
      (∑ k ∈ S_N, ∑ i : Fin 3, u_hat t k i * conf_diss_hat t k i)
    HasDerivAt (galerkinKineticEnergy S_N u_hat) (-D_tot) t := by
  have _ := h_div_free
  dsimp only
  have h_raw := derive_galerkin_energy_deriv_from_modes nu S_N u_hat nonlin_hat conf_diss_hat t h_mode_ode
  rw [h_skew t] at h_raw
  convert h_raw using 1
  ring

end NavierStokesSpectralODEIdentity

#print axioms NavierStokesSpectralODEIdentity.derive_galerkin_energy_deriv_from_modes
#print axioms NavierStokesSpectralODEIdentity.galerkin_energy_ode_identity_from_skew_nonlinearity
