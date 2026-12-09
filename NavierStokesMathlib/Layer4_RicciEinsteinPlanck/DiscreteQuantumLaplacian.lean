import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

open BigOperators Finset

namespace NavierStokesDiscreteQuantum

structure PlanckSpinNetwork (V : Type*) [Fintype V] [DecidableEq V] where
  l_P : ℝ
  hl_pos : l_P > 0
  W : V → V → ℝ
  hW_nonneg : ∀ i j : V, W i j ≥ 0
  hW_symm : ∀ i j : V, W i j = W j i

def nodeDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : PlanckSpinNetwork V) (i : V) : ℝ :=
  ∑ j : V, G.W i j

noncomputable def discretePlanckLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : PlanckSpinNetwork V) (f : V → ℝ) (i : V) : ℝ :=
  (1 / G.l_P ^ 2) * ∑ j : V, G.W i j * (f i - f j)

noncomputable def discreteDirichletEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : PlanckSpinNetwork V) (f : V → ℝ) : ℝ :=
  (1 / (2 * G.l_P ^ 2)) * ∑ i : V, ∑ j : V, G.W i j * (f i - f j) ^ 2

def discreteL2NormSq {V : Type*} [Fintype V] [DecidableEq V] (f : V → ℝ) : ℝ :=
  ∑ i : V, (f i) ^ 2

theorem discrete_laplacian_green_identity {V : Type*} [Fintype V] [DecidableEq V]
    (G : PlanckSpinNetwork V) (f : V → ℝ) :
    (∑ i : V, f i * discretePlanckLaplacian G f i) = discreteDirichletEnergy G f ∧
    discreteDirichletEnergy G f ≥ 0 := by
  have h_sum_eq :
      (∑ i : V, f i * ∑ j : V, G.W i j * (f i - f j)) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.W i j * (f i - f j) ^ 2 := by
    have h1 : (∑ i : V, f i * ∑ j : V, G.W i j * (f i - f j)) =
              ∑ i : V, ∑ j : V, G.W i j * f i * (f i - f j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ i : V, ∑ j : V, G.W i j * f i * (f i - f j)) =
              ∑ i : V, ∑ j : V, G.W i j * f j * (f j - f i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [G.hW_symm j i]
    have h_double :
        2 * (∑ i : V, ∑ j : V, G.W i j * f i * (f i - f j)) =
        ∑ i : V, ∑ j : V, G.W i j * (f i - f j) ^ 2 := by
      have h_add :
          (∑ i : V, ∑ j : V, G.W i j * f i * (f i - f j)) +
          (∑ i : V, ∑ j : V, G.W i j * f j * (f j - f i)) =
          ∑ i : V, ∑ j : V, G.W i j * (f i - f j) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    linarith
  refine ⟨?_, ?_⟩
  · unfold discretePlanckLaplacian discreteDirichletEnergy
    have h_factor :
        (∑ i : V, f i * ((1 / G.l_P ^ 2) * ∑ j : V, G.W i j * (f i - f j))) =
        (1 / G.l_P ^ 2) * ∑ i : V, f i * ∑ j : V, G.W i j * (f i - f j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h_factor, h_sum_eq]
    ring
  · unfold discreteDirichletEnergy
    have hl := G.hl_pos
    have h_nonneg : 0 ≤ ∑ i : V, ∑ j : V, G.W i j * (f i - f j) ^ 2 := by
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      have hw := G.hW_nonneg i j
      have hsq : 0 ≤ (f i - f j) ^ 2 := sq_nonneg _
      positivity
    positivity

theorem discrete_planck_laplacian_uv_cutoff {V : Type*} [Fintype V] [DecidableEq V]
    (G : PlanckSpinNetwork V) (d_max : ℝ)
    (hd_max : ∀ i : V, nodeDegree G i ≤ d_max)
    (f : V → ℝ) :
    discreteDirichletEnergy G f ≤ (2 * d_max / G.l_P ^ 2) * discreteL2NormSq f := by
  unfold discreteDirichletEnergy discreteL2NormSq
  have hl_pos := G.hl_pos
  have h_sq_ineq :
      (∑ i : V, ∑ j : V, G.W i j * (f i - f j) ^ 2) ≤
      ∑ i : V, ∑ j : V, G.W i j * (2 * (f i) ^ 2 + 2 * (f j) ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hw := G.hW_nonneg i j
    have h_alg : (f i - f j) ^ 2 ≤ 2 * (f i) ^ 2 + 2 * (f j) ^ 2 := by
      nlinarith [sq_nonneg (f i + f j)]
    exact mul_le_mul_of_nonneg_left h_alg hw
  have h_expand :
      (∑ i : V, ∑ j : V, G.W i j * (2 * (f i) ^ 2 + 2 * (f j) ^ 2)) =
      (∑ i : V, ∑ j : V, 2 * G.W i j * (f i) ^ 2) +
      (∑ i : V, ∑ j : V, 2 * G.W i j * (f j) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h_term1 :
      (∑ i : V, ∑ j : V, 2 * G.W i j * (f i) ^ 2) =
      2 * ∑ i : V, nodeDegree G i * (f i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold nodeDegree
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h_term2 :
      (∑ i : V, ∑ j : V, 2 * G.W i j * (f j) ^ 2) =
      2 * ∑ i : V, nodeDegree G i * (f i) ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold nodeDegree
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [G.hW_symm i j]
    ring
  have h_deg_bound :
      4 * (∑ i : V, nodeDegree G i * (f i) ^ 2) ≤ 4 * d_max * ∑ i : V, (f i) ^ 2 := by
    rw [Finset.mul_sum, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hfi : 0 ≤ (f i) ^ 2 := sq_nonneg (f i)
    have hdi := hd_max i
    nlinarith
  have h_pt_bound :
      (∑ i : V, ∑ j : V, G.W i j * (f i - f j) ^ 2) ≤
      4 * d_max * ∑ i : V, (f i) ^ 2 := by
    calc (∑ i : V, ∑ j : V, G.W i j * (f i - f j) ^ 2)
        ≤ ∑ i : V, ∑ j : V, G.W i j * (2 * (f i) ^ 2 + 2 * (f j) ^ 2) := h_sq_ineq
      _ = (∑ i : V, ∑ j : V, 2 * G.W i j * (f i) ^ 2) +
          (∑ i : V, ∑ j : V, 2 * G.W i j * (f j) ^ 2) := h_expand
      _ = (2 * ∑ i : V, nodeDegree G i * (f i) ^ 2) +
          (2 * ∑ i : V, nodeDegree G i * (f i) ^ 2) := by rw [h_term1, h_term2]
      _ = 4 * (∑ i : V, nodeDegree G i * (f i) ^ 2) := by ring
      _ ≤ 4 * d_max * ∑ i : V, (f i) ^ 2 := h_deg_bound
  have h_pref : 0 ≤ 1 / (2 * G.l_P ^ 2) := by positivity
  calc (1 / (2 * G.l_P ^ 2)) * ∑ i : V, ∑ j : V, G.W i j * (f i - f j) ^ 2
      ≤ (1 / (2 * G.l_P ^ 2)) * (4 * d_max * ∑ i : V, (f i) ^ 2) :=
        mul_le_mul_of_nonneg_left h_pt_bound h_pref
    _ = (2 * d_max / G.l_P ^ 2) * ∑ i : V, (f i) ^ 2 := by ring

structure DiscreteHodgeHelmholtz (V E : Type*) where
  d_div : (E → ℝ) → (V → ℝ)
  d_grad : (V → ℝ) → (E → ℝ)
  inv_lap : (V → ℝ) → (V → ℝ)
  h_poisson_inverse : ∀ u : E → ℝ, d_div (d_grad (inv_lap (d_div u))) = d_div u

def discreteLerayProjector {V E : Type*} (H : DiscreteHodgeHelmholtz V E)
    (u : E → ℝ) (e : E) : ℝ :=
  u e - H.d_grad (H.inv_lap (H.d_div u)) e

theorem discrete_leray_projects_and_idempotent {V E : Type*}
    (H : DiscreteHodgeHelmholtz V E)
    (h_div_sub : ∀ u v : E → ℝ, H.d_div (fun e ↦ u e - v e) = fun i ↦ H.d_div u i - H.d_div v i)
    (h_inv_zero : H.inv_lap (fun _ ↦ 0) = fun _ ↦ 0)
    (h_grad_zero : H.d_grad (fun _ ↦ 0) = fun _ ↦ 0)
    (u : E → ℝ) :
    H.d_div (discreteLerayProjector H u) = (fun _ ↦ 0) ∧
    discreteLerayProjector H (discreteLerayProjector H u) = discreteLerayProjector H u := by
  have h_div_zero : H.d_div (discreteLerayProjector H u) = fun _ ↦ 0 := by
    unfold discreteLerayProjector
    rw [h_div_sub, H.h_poisson_inverse]
    ext i
    ring
  refine ⟨h_div_zero, ?_⟩
  ext e
  change discreteLerayProjector H u e - H.d_grad (H.inv_lap (H.d_div (discreteLerayProjector H u))) e =
    discreteLerayProjector H u e
  rw [h_div_zero, h_inv_zero, h_grad_zero]
  ring

theorem witness_discrete_planck_laplacian :
    ∃ (G : PlanckSpinNetwork (Fin 2)) (f : Fin 2 → ℝ),
      discreteDirichletEnergy G f > 0 ∧
      discreteDirichletEnergy G f ≤ (2 * 1 / G.l_P ^ 2) * discreteL2NormSq f := by
  let G : PlanckSpinNetwork (Fin 2) := {
    l_P := 1
    hl_pos := zero_lt_one
    W := fun i j ↦ if i ≠ j then 1 else 0
    hW_nonneg := fun i j ↦ by split_ifs <;> norm_num
    hW_symm := fun i j ↦ by
      by_cases h : i = j
      · subst h; simp
      · have h2 : j ≠ i := Ne.symm h
        simp [h, h2]
  }
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hd_max : ∀ i : Fin 2, nodeDegree G i ≤ 1 := by
    intro i
    fin_cases i <;> simp [nodeDegree, G, Fin.sum_univ_two]
  have h_uv := discrete_planck_laplacian_uv_cutoff G 1 hd_max f
  have h_pos : discreteDirichletEnergy G f > 0 := by
    unfold discreteDirichletEnergy
    dsimp [G, f]
    simp [Fin.sum_univ_two]
    norm_num
  exact ⟨G, f, h_pos, h_uv⟩

end NavierStokesDiscreteQuantum