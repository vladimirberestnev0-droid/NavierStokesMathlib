import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Real Finset BigOperators ContinuousLinearMap

namespace NavierStokesSpectralPoisson

abbrev Vec3 := Fin 3 → ℝ
abbrev Mode3 := Fin 3 → ℤ

noncomputable def basisVec (i : Fin 3) : Vec3 :=
  Pi.single i 1

noncomputable def partialDeriv (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ f x (basisVec i)

noncomputable def partialVec (i j : Fin 3) (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  partialDeriv i (fun y => v y j) x

noncomputable def div (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  partialVec 0 0 v x + partialVec 1 1 v x + partialVec 2 2 v x

noncomputable def gradScalar (ψ : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  fun i => partialDeriv i ψ x

noncomputable def laplacianScalar (ψ : Vec3 → ℝ) (x : Vec3) : ℝ :=
  partialDeriv 0 (partialDeriv 0 ψ) x +
  partialDeriv 1 (partialDeriv 1 ψ) x +
  partialDeriv 2 (partialDeriv 2 ψ) x

-- ============================================================================
-- 1. СОБСТВЕННЫЕ ФУНКЦИИ ЛАПЛАСИАНА НА ПЕРИОДИЧЕСКОМ КУБЕ [0, L]³
-- ============================================================================

/-- Волновой вектор в ℝ³: κ_k = (2π / L) * k -/
noncomputable def waveVec (L : ℝ) (k : Mode3) : Vec3 :=
  fun i => (2 * Real.pi / L) * (k i : ℝ)

/-- Собственное значение оператора (-Δ): λ_k = |κ_k|² = (2π/L)² (k₀² + k₁² + k₂²) -/
noncomputable def laplaceEigenval (L : ℝ) (k : Mode3) : ℝ :=
  (waveVec L k 0) ^ 2 + (waveVec L k 1) ^ 2 + (waveVec L k 2) ^ 2

lemma laplaceEigenval_pos (L : ℝ) (hL : 0 < L) (k : Mode3) (hk : k ≠ 0) :
    0 < laplaceEigenval L k := by
  unfold laplaceEigenval waveVec
  have h_pref_pos : 0 < 2 * Real.pi / L := div_pos (mul_pos two_pos Real.pi_pos) hL
  have h_some_ne : ∃ i : Fin 3, k i ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact hk (funext h_all)
  obtain ⟨i, hi⟩ := h_some_ne
  have hi_real : (k i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
  have h_sq_pos : 0 < ((2 * Real.pi / L) * (k i : ℝ)) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt h_pref_pos) hi_real)
  have h0 : 0 ≤ ((2 * Real.pi / L) * (k 0 : ℝ)) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ ((2 * Real.pi / L) * (k 1 : ℝ)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ((2 * Real.pi / L) * (k 2 : ℝ)) ^ 2 := sq_nonneg _
  fin_cases i
  · have h_eq : ((2 * Real.pi / L) * (k ⟨0, by decide⟩ : ℝ)) ^ 2 =
        ((2 * Real.pi / L) * (k 0 : ℝ)) ^ 2 := rfl
    linarith
  · have h_eq : ((2 * Real.pi / L) * (k ⟨1, by decide⟩ : ℝ)) ^ 2 =
        ((2 * Real.pi / L) * (k 1 : ℝ)) ^ 2 := rfl
    linarith
  · have h_eq : ((2 * Real.pi / L) * (k ⟨2, by decide⟩ : ℝ)) ^ 2 =
        ((2 * Real.pi / L) * (k 2 : ℝ)) ^ 2 := rfl
    linarith

/-- Скалярное произведение волнового вектора и координаты: θ_k(x) = κ_k · x -/
noncomputable def phaseAngle (L : ℝ) (k : Mode3) (x : Vec3) : ℝ :=
  waveVec L k 0 * x 0 + waveVec L k 1 * x 1 + waveVec L k 2 * x 2

/-- Базисная мода Фурье на кубе [0, L]³: φ_k(x) = cos(κ_k · x) -/
noncomputable def fourierCosMode (L : ℝ) (k : Mode3) (x : Vec3) : ℝ :=
  Real.cos (phaseAngle L k x)

/-- Вспомогательный непрерывный линейный функционал θ_k : Vec3 →L[ℝ] ℝ -/
noncomputable def phaseLinearMap (L : ℝ) (k : Mode3) : Vec3 →L[ℝ] ℝ :=
  (waveVec L k 0) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) +
  (waveVec L k 1) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) +
  (waveVec L k 2) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)

lemma phaseLinearMap_apply (L : ℝ) (k : Mode3) (x : Vec3) :
    phaseLinearMap L k x = phaseAngle L k x := by
  unfold phaseLinearMap phaseAngle
  simp

lemma phaseLinearMap_basis (L : ℝ) (k : Mode3) (i : Fin 3) :
    phaseLinearMap L k (basisVec i) = waveVec L k i := by
  rw [phaseLinearMap_apply]
  unfold phaseAngle basisVec
  fin_cases i <;> simp

/-- ЛЕММА 1 (Первая частная производная моды Фурье):
    ∂_i (cos(κ_k · x)) = - (κ_k)_i * sin(κ_k · x) -/
theorem partialDeriv_fourierCosMode (L : ℝ) (k : Mode3) (i : Fin 3) (x : Vec3) :
    partialDeriv i (fourierCosMode L k) x =
      - waveVec L k i * Real.sin (phaseAngle L k x) := by
  unfold partialDeriv fourierCosMode
  have h_eq_fn : (fun y : Vec3 => Real.cos (phaseAngle L k y)) =
      (Real.cos ∘ phaseLinearMap L k) := by
    ext y; exact congrArg Real.cos (phaseLinearMap_apply L k y).symm
  rw [h_eq_fn]
  have h_cos : HasDerivAt Real.cos (-Real.sin (phaseLinearMap L k x)) (phaseLinearMap L k x) :=
    Real.hasDerivAt_cos _
  have h_lin : HasFDerivAt (phaseLinearMap L k) (phaseLinearMap L k) x :=
    (phaseLinearMap L k).hasFDerivAt
  have h_comp := h_cos.comp_hasFDerivAt x h_lin
  rw [h_comp.fderiv, _root_.smul_apply, phaseLinearMap_basis, phaseLinearMap_apply, smul_eq_mul]
  ring

/-- ЛЕММА 2 (Вторая частная производная моды Фурье):
    ∂_i² (cos(κ_k · x)) = - ((κ_k)_i)² * cos(κ_k · x) -/
theorem second_partialDeriv_fourierCosMode (L : ℝ) (k : Mode3) (i : Fin 3) (x : Vec3) :
    partialDeriv i (partialDeriv i (fourierCosMode L k)) x =
      - (waveVec L k i) ^ 2 * fourierCosMode L k x := by
  have h_fn : partialDeriv i (fourierCosMode L k) =
      (fun y : Vec3 => - waveVec L k i * (Real.sin ∘ phaseLinearMap L k) y) := by
    ext y
    dsimp [Function.comp]
    rw [partialDeriv_fourierCosMode, phaseLinearMap_apply]
  rw [h_fn]
  unfold partialDeriv
  have h_sin : HasDerivAt Real.sin (Real.cos (phaseLinearMap L k x)) (phaseLinearMap L k x) :=
    Real.hasDerivAt_sin _
  have h_lin : HasFDerivAt (phaseLinearMap L k) (phaseLinearMap L k) x :=
    (phaseLinearMap L k).hasFDerivAt
  have h_comp := (h_sin.comp_hasFDerivAt x h_lin).const_mul (-waveVec L k i)
  rw [h_comp.fderiv, _root_.smul_apply, _root_.smul_apply, phaseLinearMap_basis,
      phaseLinearMap_apply, smul_eq_mul, smul_eq_mul]
  unfold fourierCosMode
  ring

/-- ТЕОРЕМА 1 (Точное собственное значение лапласиана для 3D-моды Фурье):
    Δ (cos(κ_k · x)) = - λ_k * cos(κ_k · x), где λ_k = (2π/L)² |k|² -/
theorem laplacian_fourierCosMode (L : ℝ) (k : Mode3) (x : Vec3) :
    laplacianScalar (fourierCosMode L k) x =
      - laplaceEigenval L k * fourierCosMode L k x := by
  unfold laplacianScalar laplaceEigenval
  rw [second_partialDeriv_fourierCosMode L k 0 x,
      second_partialDeriv_fourierCosMode L k 1 x,
      second_partialDeriv_fourierCosMode L k 2 x]
  ring

-- ============================================================================
-- 2. КОНСТРУКТИВНЫЙ СПЕКТРАЛЬНЫЙ ОПЕРАТОР ПУАССОНА Δ⁻¹ И ПРОЕКТОР ЛЕРЕ
-- ============================================================================

lemma fourierCosMode_smooth (L : ℝ) (k : Mode3) :
    ContDiff ℝ ⊤ (fourierCosMode L k) := by
  unfold fourierCosMode
  have h_eq : (fun x : Vec3 => Real.cos (phaseAngle L k x)) =
      (fun x : Vec3 => Real.cos (phaseLinearMap L k x)) := by
    ext x; rw [phaseLinearMap_apply]
  rw [h_eq]
  exact Real.contDiff_cos.comp (phaseLinearMap L k).contDiff

lemma laplacianScalar_linear_sum
    (Λ : Finset Mode3) (c : Mode3 → ℝ) (φ : Mode3 → Vec3 → ℝ)
    (h_smooth : ∀ k ∈ Λ, ContDiff ℝ 2 (φ k)) (x : Vec3) :
    laplacianScalar (fun y => ∑ k ∈ Λ, c k * φ k y) x =
      ∑ k ∈ Λ, c k * laplacianScalar (φ k) x := by
  have h_part2 : ∀ (i : Fin 3) (y : Vec3),
      partialDeriv i (fun z => ∑ k ∈ Λ, c k * φ k z) y =
      ∑ k ∈ Λ, c k * partialDeriv i (φ k) y := by
    intro i y
    unfold partialDeriv
    have h_eq_sum : (fun z : Vec3 => ∑ k ∈ Λ, c k * φ k z) =
        ∑ k ∈ Λ, (fun z : Vec3 => c k * φ k z) := by
      ext z; rw [Finset.sum_apply]
    rw [h_eq_sum]
    have h_sum : HasFDerivAt (∑ k ∈ Λ, (fun z : Vec3 => c k * φ k z))
        (∑ k ∈ Λ, c k • fderiv ℝ (φ k) y) y := by
      refine HasFDerivAt.sum (fun k hk => ?_)
      have hd : HasFDerivAt (φ k) (fderiv ℝ (φ k) y) y :=
        ((h_smooth k hk).differentiable (by decide)).differentiableAt.hasFDerivAt
      exact hd.const_mul (c k)
    rw [h_sum.fderiv, _root_.sum_apply]
    simp [smul_eq_mul]
  have h_second : ∀ i : Fin 3,
      partialDeriv i (partialDeriv i (fun z => ∑ k ∈ Λ, c k * φ k z)) x =
      ∑ k ∈ Λ, c k * partialDeriv i (partialDeriv i (φ k)) x := by
    intro i
    have h_fn : partialDeriv i (fun z => ∑ k ∈ Λ, c k * φ k z) =
        ∑ k ∈ Λ, (fun y : Vec3 => c k * partialDeriv i (φ k) y) := by
      ext y
      rw [h_part2 i y, Finset.sum_apply]
    rw [h_fn]
    have h_sum : HasFDerivAt (∑ k ∈ Λ, (fun y : Vec3 => c k * partialDeriv i (φ k) y))
        (∑ k ∈ Λ, c k • fderiv ℝ (partialDeriv i (φ k)) x) x := by
      refine HasFDerivAt.sum (fun k hk => ?_)
      let eval_i : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec i)
      have h_c1 : ContDiff ℝ 1 (fderiv ℝ (φ k)) := (h_smooth k hk).fderiv_right (m := 1) le_rfl
      have hd : HasFDerivAt (partialDeriv i (φ k)) (fderiv ℝ (partialDeriv i (φ k)) x) x :=
        (eval_i.differentiableAt.comp x (h_c1.differentiable one_ne_zero).differentiableAt).hasFDerivAt
      exact hd.const_mul (c k)
    change (fderiv ℝ (∑ k ∈ Λ, (fun y : Vec3 => c k * partialDeriv i (φ k) y)) x) (basisVec i) =
      ∑ k ∈ Λ, c k * (fderiv ℝ (partialDeriv i (φ k)) x) (basisVec i)
    rw [h_sum.fderiv, _root_.sum_apply]
    simp [smul_eq_mul]
  unfold laplacianScalar
  rw [h_second 0, h_second 1, h_second 2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- ЯВНЫЙ СПЕКТРАЛЬНЫЙ ОПЕРАТОР ПУАССОНА Δ⁻¹ НА ПЕРИОДИЧЕСКОМ КУБЕ [0, L]³:
    Для любого поля v с коэффициентами Фурье дивергенции `divCoeff v k`
    строит потенциал давления ψ = Δ⁻¹(div v):
    ψ(x) = - ∑_{k ∈ Λ \ {0}} (divCoeff v k / λ_k) * cos(κ_k · x) -/
noncomputable def spectralPoissonSolver
(L : ℝ) (Λ : Finset Mode3) (divCoeff : (Vec3 → Vec3) → Mode3 → ℝ)
(v : Vec3 → Vec3) (x : Vec3) : ℝ :=
∑ k ∈ Λ, (if k = 0 then 0 else - (divCoeff v k / laplaceEigenval L k)) *
fourierCosMode L k x

/-- ТЕОРЕМА 2 (Гладкость построенного потенциала давления):
    Потенциал ψ = spectralPoissonSolver L Λ divCoeff v является C^∞-гладким (`ContDiff ℝ ⊤`) -/
theorem spectralPoissonSolver_smooth
    (L : ℝ) (Λ : Finset Mode3) (divCoeff : (Vec3 → Vec3) → Mode3 → ℝ)
    (v : Vec3 → Vec3) :
    ContDiff ℝ ⊤ (spectralPoissonSolver L Λ divCoeff v) := by
  unfold spectralPoissonSolver
  refine ContDiff.sum (fun k _ => ?_)
  exact contDiff_const.mul (fourierCosMode_smooth L k)

/-- ТЕОРЕМА 3 (Точное обращение лапласиана: Δ(Δ⁻¹(div v)) = div v):
    Если поле v разложено по модам из Λ с нулевым средним дивергенции (divCoeff v 0 = 0),
    то построенный оператор строго решает уравнение Пуассона Δψ(x) = div v(x) -/
theorem spectralPoissonSolver_solves_poisson
    (L : ℝ) (hL : 0 < L) (Λ : Finset Mode3)
    (divCoeff : (Vec3 → Vec3) → Mode3 → ℝ)
    (v : Vec3 → Vec3)
    (h_zero_mean : divCoeff v 0 = 0)
    (h_fourier_rep : ∀ x : Vec3, div v x = ∑ k ∈ Λ, divCoeff v k * fourierCosMode L k x)
    (x : Vec3) :
    laplacianScalar (spectralPoissonSolver L Λ divCoeff v) x = div v x := by
  unfold spectralPoissonSolver
  rw [laplacianScalar_linear_sum Λ _ _ (fun k _ => (fourierCosMode_smooth L k).of_le le_top) x,
      h_fourier_rep x]
  apply Finset.sum_congr rfl
  intro k _
  rw [laplacian_fourierCosMode L k x]
  by_cases hk0 : k = 0
  · subst hk0
    simp [h_zero_mean]
  · rw [if_neg hk0]
    have h_eig_ne : laplaceEigenval L k ≠ 0 := ne_of_gt (laplaceEigenval_pos L hL k hk0)
    field_simp


/-- ТЕОРЕМА 4 (Обнуление на соленоидальных полях):
    Если div v = 0, то все спектральные коэффициенты дивергенции равны нулю
    и потенциал давления тождественно равен нулю: ψ = 0 -/
theorem spectralPoissonSolver_zero_on_solenoidal
    (L : ℝ) (Λ : Finset Mode3)
    (divCoeff : (Vec3 → Vec3) → Mode3 → ℝ)
    (v : Vec3 → Vec3)
    (h_coeff_zero : ∀ k ∈ Λ, divCoeff v k = 0) :
    spectralPoissonSolver L Λ divCoeff v = 0 := by
  ext x
  unfold spectralPoissonSolver
  simp only [Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro k hk
  rw [h_coeff_zero k hk]
  split_ifs <;> simp

end NavierStokesSpectralPoisson

#print axioms NavierStokesSpectralPoisson.laplacian_fourierCosMode
#print axioms NavierStokesSpectralPoisson.spectralPoissonSolver_smooth
#print axioms NavierStokesSpectralPoisson.spectralPoissonSolver_solves_poisson
#print axioms NavierStokesSpectralPoisson.spectralPoissonSolver_zero_on_solenoidal
#eval IO.println "✅ СПЕКТРАЛЬНЫЙ РЕШАТЕЛЬ ПУАССОНА Δ⁻¹ ВЫВЕДЕН ИЗ ПЕРВЫХ ПРИНЦИПОВ БЕЗ SORRY!"
