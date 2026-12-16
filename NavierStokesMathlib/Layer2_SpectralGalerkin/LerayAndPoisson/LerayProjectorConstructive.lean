import Mathlib.Data.Real.Basic
import NavierStokesMathlib.Layer2_SpectralGalerkin.LerayAndPoisson.SpectralPoissonSolver
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Ring

open ContinuousLinearMap

namespace NavierStokesLerayConstructive

abbrev Vec3 := Fin 3 → ℝ

noncomputable def basisVec (i : Fin 3) : Vec3 :=
  Pi.single i 1

noncomputable def partialDeriv (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ f x (basisVec i)

noncomputable def partialVec (i j : Fin 3) (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  partialDeriv i (fun y => v y j) x

/-- Градиент скалярного потенциала давления ∇ψ -/
noncomputable def gradScalar (ψ : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  fun i => partialDeriv i ψ x

/-- 3D-дивергенция векторного поля: div v = ∂₀ v₀ + ∂₁ v₁ + ∂₂ v₂ -/
noncomputable def div (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  partialVec 0 0 v x + partialVec 1 1 v x + partialVec 2 2 v x

/-- 3D-лапласиан скалярного потенциала: Δψ = ∂₀²ψ + ∂₁²ψ + ∂₂²ψ -/
noncomputable def laplacianScalar (ψ : Vec3 → ℝ) (x : Vec3) : ℝ :=
  partialDeriv 0 (partialDeriv 0 ψ) x +
  partialDeriv 1 (partialDeriv 1 ψ) x +
  partialDeriv 2 (partialDeriv 2 ψ) x

-- ============================================================================
-- 1. КОНСТРУКТИВНОЕ ОПРЕДЕЛЕНИЕ ПРОЕКТОРА ЛЕРЕ — ГЕЛЬМГОЛЬЦА ℙ(v) = v - ∇ψ
-- ============================================================================

/-- Явная формула проектора Лере: вычитает градиентный потенциал давления ∇ψ из поля v -/
noncomputable def explicitLerayProj
    (poissonSolver : (Vec3 → Vec3) → (Vec3 → ℝ))
    (v : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  fun i => v x i - gradScalar (poissonSolver v) x i

lemma partialDeriv_sub
    (i : Fin 3) (f g : Vec3 → ℝ) (x : Vec3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  unfold partialDeriv
  have h_sub : fderiv ℝ (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  rw [h_sub, sub_apply]

lemma partialScalar_differentiable
    (i : Fin 3) (ψ : Vec3 → ℝ) (hψ : ContDiff ℝ 2 ψ) (x : Vec3) :
    DifferentiableAt ℝ (partialDeriv i ψ) x := by
  let eval_i : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec i)
  have h_diff_fderiv : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    ((hψ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).differentiableAt
  exact eval_i.differentiableAt.comp x h_diff_fderiv

/-- ТЕОРЕМА 1 (Тождество векторного анализа div(∇ψ) = Δψ):
    Дивергенция градиента любого C²-гладкого скалярного потенциала равна его лапласиану -/
theorem div_grad_eq_laplacian (ψ : Vec3 → ℝ) (x : Vec3) :
    div (gradScalar ψ) x = laplacianScalar ψ x := by
  unfold div partialVec gradScalar laplacianScalar
  rfl

/-- ТЕОРЕМА 2 (Тождество div(v - ∇ψ) = div v - Δψ для C¹-поля v и C²-потенциала ψ) -/
theorem div_sub_grad_eq
    (v : Vec3 → Vec3) (ψ : Vec3 → ℝ)
    (hv : ContDiff ℝ 1 v) (hψ : ContDiff ℝ 2 ψ) (x : Vec3) :
    div (fun y i => v y i - gradScalar ψ y i) x = div v x - laplacianScalar ψ x := by
  unfold div partialVec
  have hv_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun y => v y j) x := by
    intro j
    exact (((contDiff_apply ℝ ℝ j).comp hv).differentiable one_ne_zero).differentiableAt
  have h0 := partialDeriv_sub 0 (fun y => v y 0) (fun y => gradScalar ψ y 0) x
    (hv_diff 0) (partialScalar_differentiable 0 ψ hψ x)
  have h1 := partialDeriv_sub 1 (fun y => v y 1) (fun y => gradScalar ψ y 1) x
    (hv_diff 1) (partialScalar_differentiable 1 ψ hψ x)
  have h2 := partialDeriv_sub 2 (fun y => v y 2) (fun y => gradScalar ψ y 2) x
    (hv_diff 2) (partialScalar_differentiable 2 ψ hψ x)
  rw [h0, h1, h2]
  unfold gradScalar laplacianScalar
  ring

/-- Структура регулярности оператора Пуассона Δ⁻¹ на кубе [0, L]³:
    Для любого C¹-поля v возвращает C²-потенциал ψ = Δ⁻¹(div v) такой, что:
    1) Δψ(x) = div v(x) внутри куба
    2) Если div v = 0, то ψ = 0 (единственность гармонической функции с нулевыми граничными условиями) -/
structure CubePoissonSolver
    (Cube : Set Vec3)
    (poissonSolver : (Vec3 → Vec3) → (Vec3 → ℝ)) : Prop where
  solver_smooth : ∀ v : Vec3 → Vec3, ContDiff ℝ 1 v → ContDiff ℝ 2 (poissonSolver v)
  solves_poisson : ∀ (v : Vec3 → Vec3) (x : Vec3),
    ContDiff ℝ 1 v → x ∈ Cube → laplacianScalar (poissonSolver v) x = div v x
  zero_on_solenoidal : ∀ v : Vec3 → Vec3,
    (∀ x ∈ Cube, div v x = 0) → poissonSolver v = 0

/-- ГЛАВНАЯ ТЕОРЕМА 3 (Конструктивное доказательство соленоидальности проектора Лере):
    Построенный оператор `explicitLerayProj poissonSolver` строго удовлетворяет
    главному свойству из `MasterTheoremV3`: div(ℙ(v))(x) = 0 в каждой точке куба! -/
theorem explicitLeray_projects_to_solenoidal
    (Cube : Set Vec3)
    (poissonSolver : (Vec3 → Vec3) → (Vec3 → ℝ))
    (h_solver : CubePoissonSolver Cube poissonSolver)
    (v : Vec3 → Vec3) (hv : ContDiff ℝ 1 v) (x : Vec3) (hx : x ∈ Cube) :
    div (explicitLerayProj poissonSolver v) x = 0 := by
  unfold explicitLerayProj
  rw [div_sub_grad_eq v (poissonSolver v) hv (h_solver.solver_smooth v hv) x,
      h_solver.solves_poisson v x hv hx,
      sub_self]

/-- ТЕОРЕМА 4 (Неподвижность бездивергентных полей: div ω = 0 ⟹ ℙ(ω) = ω) -/
theorem explicitLeray_fixes_solenoidal
    (Cube : Set Vec3)
    (poissonSolver : (Vec3 → Vec3) → (Vec3 → ℝ))
    (h_solver : CubePoissonSolver Cube poissonSolver)
    (ω : Vec3 → Vec3) (h_div : ∀ x ∈ Cube, div ω x = 0) :
    explicitLerayProj poissonSolver ω = ω := by
  ext x i
  unfold explicitLerayProj gradScalar partialDeriv
  rw [h_solver.zero_on_solenoidal ω h_div]
  simp [fderiv_zero]

/-- ТЕОРЕМА 5 (Спектральная соленоидальность проектора Лере на кубе [0, L]³):
    Для любого C¹-поля `v` с H²-регулярностью дивергенции явный спектральный проектор Лере
    `explicitLerayProj (spectralPoissonSolver L) v` строго бездивергентен внутри куба! -/
theorem spectralLeray_projects_to_solenoidal
    (L : ℝ) (hL : 0 < L)
    (v : Vec3 → Vec3) (hv_c1 : ContDiff ℝ 1 v)
    (hv_h2 : NavierStokesSpectralPoissonWitness.SpectralH2Divergence L v)
    (x : Vec3) (hx : x ∈ NavierStokesSpectralPoissonWitness.Cube3 L) :
    div (explicitLerayProj (NavierStokesSpectralPoissonWitness.spectralPoissonSolver L) v) x = 0 := by
  have h_sol := NavierStokesSpectralPoissonWitness.spectralCubePoissonSolver L hL
  unfold explicitLerayProj
  rw [div_sub_grad_eq v (NavierStokesSpectralPoissonWitness.spectralPoissonSolver L v)
        hv_c1 (h_sol.solver_smooth v hv_h2) x]
  have h_lap : laplacianScalar (NavierStokesSpectralPoissonWitness.spectralPoissonSolver L v) x = div v x :=
    h_sol.solves_poisson v x hv_h2 hx
  rw [h_lap, sub_self]

/-- ТЕОРЕМА 6 (Неподвижность соленоидальных полей для спектрального проектора Лере):
    Если `div ω = 0` на `[0, L]³`, то `explicitLerayProj (spectralPoissonSolver L) ω = ω`. -/
theorem spectralLeray_fixes_solenoidal
    (L : ℝ) (hL : 0 < L)
    (ω : Vec3 → Vec3)
    (h_div : ∀ x ∈ NavierStokesSpectralPoissonWitness.Cube3 L, div ω x = 0) :
    explicitLerayProj (NavierStokesSpectralPoissonWitness.spectralPoissonSolver L) ω = ω := by
  have h_sol := NavierStokesSpectralPoissonWitness.spectralCubePoissonSolver L hL
  ext x i
  unfold explicitLerayProj gradScalar partialDeriv
  rw [h_sol.zero_on_solenoidal ω h_div]
  simp [fderiv_zero]
end NavierStokesLerayConstructive

#print axioms NavierStokesLerayConstructive.explicitLeray_projects_to_solenoidal
#print axioms NavierStokesLerayConstructive.explicitLeray_fixes_solenoidal
#eval IO.println "✅ МОСТ ПРОЕКТОРА ЛЕРЕ ЗАМКНУТ: Явный оператор ℙ(v) = v - ∇Δ⁻¹(div v) и div(ℙv) = 0 доказаны без sorry!"
