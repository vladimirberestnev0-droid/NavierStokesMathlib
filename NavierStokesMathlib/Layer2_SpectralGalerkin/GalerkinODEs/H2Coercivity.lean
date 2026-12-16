import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import NavierStokesMathlib.Layer2_SpectralGalerkin.LerayAndPoisson.SpectralPoissonSolver.Bounds

open Real Finset

namespace NavierStokesSpectralPoissonWitness

set_option maxHeartbeats 1600000

/-- Ключевое алгебраическое тождество: `λ_k² · (d̂_k / λ_k)² = d̂_k²` для `λ_k ≠ 0`. -/
lemma eigenval_sq_mul_div_sq_eq (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (k : Mode3) (hk : k ≠ 0) :
    (laplaceEigenval L k) ^ 2 * (fourierDivCoeff L v k / laplaceEigenval L k) ^ 2 =
      (fourierDivCoeff L v k) ^ 2 := by
  have h_eig_ne : laplaceEigenval L k ≠ 0 := ne_of_gt (laplaceEigenval_pos L hL k hk)
  field_simp [h_eig_ne]


/-- Суммируемость квадратов коэффициентов дивергенции `∑' k, d̂_k²` из `hv.h2_summable`. -/
lemma summable_sq_fourierDivCoeff (L : ℝ) (v : Vec3 → Vec3)
    (hv : SpectralH2Divergence L v) :
    Summable (fun k : Mode3 => (fourierDivCoeff L v k) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) (hv.h2_summable.mul_left 1)
  have h_k_nn : 0 ≤ NavierStokesEpsteinZeta.latticeNormSq k := by
    unfold NavierStokesEpsteinZeta.latticeNormSq
    positivity
  have h_ge1 : 1 ≤ (1 + NavierStokesEpsteinZeta.latticeNormSq k) ^ 2 := by
    have : 1 ≤ 1 + NavierStokesEpsteinZeta.latticeNormSq k := by linarith
    nlinarith
  nlinarith [sq_nonneg (fourierDivCoeff L v k)]

/-- Суммируемость H²-взвешенных коэффициентов потенциала:
    `∑' k, λ_k² · (d̂_k / λ_k)² = ∑' k, d̂_k²` для `k ≠ 0`. -/
lemma summable_H2_weighted_potential (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (hv : SpectralH2Divergence L v) :
    Summable (fun k : Mode3 =>
      (laplaceEigenval L k) ^ 2 *
        (if k = 0 then 0 else fourierDivCoeff L v k / laplaceEigenval L k) ^ 2) := by
  have h_sq_sum := summable_sq_fourierDivCoeff L v hv
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) h_sq_sum
  · by_cases hk : k = 0
    · simp [hk]
    · simp [hk]; positivity
  · by_cases hk : k = 0
    · simp [hk]
      exact sq_nonneg _
    · simp only [hk, ↓reduceIte]
      rw [eigenval_sq_mul_div_sq_eq L hL v k hk]

/-- **ГЛАВНАЯ ТЕОРЕМА (Эллиптическая коэрцитивность решателя Пуассона в H²):**
    Для любого поля `v` с `SpectralH2Divergence L v` выполняется количественная оценка
    `∑' k ≠ 0, λ_k² · (d̂_k / λ_k)² ≤ ∑' k, d̂_k²`, то есть
    `‖ψ‖_{H²}² ≤ ‖div v‖_{L²}²` с константой `C = 1`. -/
theorem spectralPoissonSolver_H2_bound (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (hv : SpectralH2Divergence L v) :
    ∃ C : ℝ, 0 < C ∧
      ∑' k : Mode3,
        (laplaceEigenval L k) ^ 2 *
          (if k = 0 then 0 else fourierDivCoeff L v k / laplaceEigenval L k) ^ 2 ≤
        C * ∑' k : Mode3, (fourierDivCoeff L v k) ^ 2 := by
  refine ⟨1, zero_lt_one, ?_⟩
  have h_eq : ∀ k : Mode3,
      (laplaceEigenval L k) ^ 2 *
        (if k = 0 then 0 else fourierDivCoeff L v k / laplaceEigenval L k) ^ 2 =
      if k = 0 then 0 else (fourierDivCoeff L v k) ^ 2 := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      exact eigenval_sq_mul_div_sq_eq L hL v k hk
  simp only [h_eq, one_mul]
  have h_sum := summable_sq_fourierDivCoeff L v hv
  have h_sum_ite : Summable (fun k : Mode3 => if k = 0 then 0 else (fourierDivCoeff L v k) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => ?_)
      (fun k => by by_cases hk : k = 0 <;> simp [hk, sq_nonneg]) h_sum
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk]; positivity
  exact h_sum_ite.tsum_le_tsum (fun k => by by_cases hk : k = 0 <;> simp [hk, sq_nonneg]) h_sum

end NavierStokesSpectralPoissonWitness

#print axioms NavierStokesSpectralPoissonWitness.spectralPoissonSolver_H2_bound
#check @NavierStokesSpectralPoissonWitness.spectralPoissonSolver_H2_bound
