import NavierStokesMathlib.Layer1_Foundations.GeometryAndPoincare.Core
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Ring

open ContinuousLinearMap

namespace NavierStokesVectorCalculus

/-- Трёхмерное координатное пространство ℝ³ -/
abbrev Vec3 := Fin 3 → ℝ

/-- Стандартный базисный вектор e_i в ℝ³ -/
noncomputable def basisVec (i : Fin 3) : Vec3 :=
  Pi.single i 1

/-- Частная производная ∂_i f(x) для скалярной функции f : Vec3 → ℝ -/
noncomputable def partialDeriv (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ f x (basisVec i)

/-- Частная производная ∂_i u_j(x) для векторного поля u : Vec3 → Vec3 -/
noncomputable def partialVec (i j : Fin 3) (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  partialDeriv i (fun y => u y j) x

/-- Явный 3D-ротор (завихренность) ω = rot u -/
noncomputable def curl (u : Vec3 → Vec3) (x : Vec3) : Vec3
  | 0 => partialVec 1 2 u x - partialVec 2 1 u x
  | 1 => partialVec 2 0 u x - partialVec 0 2 u x
  | 2 => partialVec 0 1 u x - partialVec 1 0 u x

/-- Явная 3D-дивергенция векторного поля: div v = ∂₀ v₀ + ∂₁ v₁ + ∂₂ v₂ -/
noncomputable def div (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  partialVec 0 0 v x + partialVec 1 1 v x + partialVec 2 2 v x

/-- Лемма 1.1: Теорема Шварца о равенстве смешанных частных производных
    ∂_i (∂_j f)(x) = ∂_j (∂_i f)(x) для C²-гладкой функции -/
theorem schwarz_partial_comm
    (f : Vec3 → ℝ) (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : Vec3) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  unfold partialDeriv
  let eval_i : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec i)
  let eval_j : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec j)
  -- Из C²-гладкости f следует C¹-гладкость fderiv ℝ f, а значит и его дифференцируемость
  have h_c1_fderiv : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) le_rfl
  have h_diff1 : Differentiable ℝ (fderiv ℝ f) := h_c1_fderiv.differentiable one_ne_zero
  have h_diff_fderiv : DifferentiableAt ℝ (fderiv ℝ f) x := h_diff1.differentiableAt
  -- Вычисляем производную Фреше от (fun y => fderiv ℝ f y (basisVec j)) по цепному правилу
  have h1 : fderiv ℝ (fun y => eval_j (fderiv ℝ f y)) x =
      eval_j.comp (fderiv ℝ (fderiv ℝ f) x) :=
    (eval_j.hasFDerivAt.comp x h_diff_fderiv.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun y => eval_i (fderiv ℝ f y)) x =
      eval_i.comp (fderiv ℝ (fderiv ℝ f) x) :=
    (eval_i.hasFDerivAt.comp x h_diff_fderiv.hasFDerivAt).fderiv
  change (fderiv ℝ (fun y => eval_j (fderiv ℝ f y)) x) (basisVec i) =
         (fderiv ℝ (fun y => eval_i (fderiv ℝ f y)) x) (basisVec j)
  rw [h1, h2]
  simp only [ContinuousLinearMap.comp_apply, eval_i, eval_j, ContinuousLinearMap.apply_apply]
  -- Применяем теорему Шварца (second_derivative_symmetric)
  have hf_diff : ∀ y, HasFDerivAt f (fderiv ℝ f y) y :=
    fun y => (hf.differentiable (by decide)).differentiableAt.hasFDerivAt
  have hf2_diff : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    h_diff_fderiv.hasFDerivAt
  exact second_derivative_symmetric hf_diff hf2_diff (basisVec i) (basisVec j)

/-- Вспомогательная лемма: линейность частной производной для разности функций -/
theorem partialDeriv_sub
    (i : Fin 3) (f g : Vec3 → ℝ) (x : Vec3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  unfold partialDeriv
  have h_sub : fderiv ℝ (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  rw [h_sub, sub_apply]

/-- Лемма о дифференцируемости частной производной компоненты C²-поля -/
lemma partialVec_differentiable
    (i j : Fin 3) (u : Vec3 → Vec3) (hu : ContDiff ℝ 2 u) (x : Vec3) :
    DifferentiableAt ℝ (partialVec i j u) x := by
  have hu_j : ContDiff ℝ 2 (fun y => u y j) :=
    (contDiff_apply ℝ ℝ j).comp hu
  let eval_i : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec i)
  have h_diff_fderiv : DifferentiableAt ℝ (fderiv ℝ (fun y => u y j)) x :=
    ((hu_j.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).differentiableAt
  exact eval_i.differentiableAt.comp x h_diff_fderiv

/-- ГЛАВНАЯ ТЕОРЕМА ШАГА 1:
    Дивергенция ротора любого C²-гладкого векторного поля в ℝ³ тождественно равна нулю:
    div(rot u)(x) = 0 -/
theorem div_curl_eq_zero
    (u : Vec3 → Vec3) (hu : ContDiff ℝ 2 u) (x : Vec3) :
    div (curl u) x = 0 := by
  unfold div partialVec
  have hc0 : partialDeriv 0 (fun y => curl u y 0) x =
      partialDeriv 0 (partialVec 1 2 u) x - partialDeriv 0 (partialVec 2 1 u) x :=
    partialDeriv_sub 0 _ _ x (partialVec_differentiable 1 2 u hu x) (partialVec_differentiable 2 1 u hu x)
  have hc1 : partialDeriv 1 (fun y => curl u y 1) x =
      partialDeriv 1 (partialVec 2 0 u) x - partialDeriv 1 (partialVec 0 2 u) x :=
    partialDeriv_sub 1 _ _ x (partialVec_differentiable 2 0 u hu x) (partialVec_differentiable 0 2 u hu x)
  have hc2 : partialDeriv 2 (fun y => curl u y 2) x =
      partialDeriv 2 (partialVec 0 1 u) x - partialDeriv 2 (partialVec 1 0 u) x :=
    partialDeriv_sub 2 _ _ x (partialVec_differentiable 0 1 u hu x) (partialVec_differentiable 1 0 u hu x)
  rw [hc0, hc1, hc2]
  have hu0 : ContDiff ℝ 2 (fun y => u y 0) := (contDiff_apply ℝ ℝ 0).comp hu
  have hu1 : ContDiff ℝ 2 (fun y => u y 1) := (contDiff_apply ℝ ℝ 1).comp hu
  have hu2 : ContDiff ℝ 2 (fun y => u y 2) := (contDiff_apply ℝ ℝ 2).comp hu
  have s01 : partialDeriv 0 (partialVec 1 2 u) x = partialDeriv 1 (partialVec 0 2 u) x :=
    schwarz_partial_comm (fun y => u y 2) hu2 0 1 x
  have s12 : partialDeriv 1 (partialVec 2 0 u) x = partialDeriv 2 (partialVec 1 0 u) x :=
    schwarz_partial_comm (fun y => u y 0) hu0 1 2 x
  have s20 : partialDeriv 2 (partialVec 0 1 u) x = partialDeriv 0 (partialVec 2 1 u) x :=
    schwarz_partial_comm (fun y => u y 1) hu1 2 0 x
  rw [s01, s12, s20]
  ring

end NavierStokesVectorCalculus

#print axioms NavierStokesVectorCalculus.div_curl_eq_zero
#eval IO.println "✅ ШАГ 1 ЗАВЕРШЁН: Тождество div(rot u) = 0 доказано из теоремы Шварца без sorry!"
