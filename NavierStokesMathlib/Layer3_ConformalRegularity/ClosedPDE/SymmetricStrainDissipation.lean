import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Finset BigOperators

namespace NavierStokesSymmetricStrain

-- ============================================================================
-- 1. ТЕНЗОР СКОРОСТЕЙ ДЕФОРМАЦИЙ S_ij И ТЕНЗОР ЗАВИХРЁННОСТИ Ω_ij В ℝ³
-- ============================================================================

/-- Матрица 3×3 градиента скорости G_ij = ∂_j u_i -/
abbrev GradMatrix3 := Fin 3 → Fin 3 → ℝ

/-- Симметричный тензор скоростей деформаций: S_ij = (1/2) (G_ij + G_ji) -/
noncomputable def strainTensor (G : GradMatrix3) (i j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * (G i j + G j i)

/-- Антисимметричный тензор вращения (завихрённости): Ω_ij = (1/2) (G_ij - G_ji) -/
noncomputable def rotationTensor (G : GradMatrix3) (i j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * (G i j - G j i)

/-- Квадрат нормы Фробениуса тензора 3×3: ‖A‖_F² = ∑_{i,j} A_ij² -/
noncomputable def frobeniusNormSq (A : GradMatrix3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2

/-- Двойная свёртка (скалярное произведение) двух тензоров 3×3: A : B = ∑_{i,j} A_ij B_ij -/
noncomputable def tensorDoubleDot (A B : GradMatrix3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

/-- Вспомогательная лемма разложения суммы по Fin 3 на 3 слагаемых -/
lemma sum_fin3 (f : Fin 3 → ℝ) :
    (∑ i : Fin 3, f i) = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = insert 0 (insert 1 {2}) := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring


/-- ЛЕММА 1 (Разложение градиента скорости на симметричную и антисимметричную части):
    G_ij = S_ij + Ω_ij -/
lemma grad_eq_strain_add_rotation (G : GradMatrix3) (i j : Fin 3) :
    G i j = strainTensor G i j + rotationTensor G i j := by
  unfold strainTensor rotationTensor
  ring

/-- ЛЕММА 2 (Ортогональность тензора деформаций S и тензора завихрённости Ω):
    S : Ω = ∑_{i,j} S_ij Ω_ij = 0 -/
lemma strain_orthogonal_rotation (G : GradMatrix3) :
    tensorDoubleDot (strainTensor G) (rotationTensor G) = 0 := by
  unfold tensorDoubleDot strainTensor rotationTensor
  simp only [sum_fin3]
  ring

/-- ТЕОРЕМА 1 (Тождество Кэли — Стокса для мощности вязкой диссипации):
    Двойная свёртка симметричного тензора деформаций с полным градиентом скорости
    строго равна квадрату нормы Фробениуса тензора деформаций:
    S : ∇u = ‖S‖_F² ≥ 0 -/
theorem strain_double_dot_grad_eq_norm_sq (G : GradMatrix3) :
    tensorDoubleDot (strainTensor G) G = frobeniusNormSq (strainTensor G) := by
  unfold tensorDoubleDot frobeniusNormSq strainTensor
  simp only [sum_fin3]
  ring

-- ============================================================================
-- 2. КОЭРЦИТИВНОСТЬ ПОЛНОГО РЕЛЯТИВИСТСКОГО ТЕНЗОРА НАПРЯЖЕНИЙ Π = 2 ν φ² S
-- ============================================================================

/-- Полный вязкий тензор напряжений с конформным фактором φ² ≥ 1:
    Π_ij = 2 · ν · φ² · S_ij (прямой нерелятивистский предел π_μν = -2 η_eff σ_μν) -/
noncomputable def conformalViscousStressTensor
    (nu phi_sq : ℝ) (G : GradMatrix3) (i j : Fin 3) : ℝ :=
  2 * nu * phi_sq * strainTensor G i j

/-- ТЕОРЕМА 2 (Строгая коэрцитивность полного тензора вязких напряжений):
    При ν > 0 и конформном барьере φ² ≥ 1 локальная мощность диссипации
    Π : ∇u = 2 ν φ² ‖S‖_F² ограничена снизу классической диссипацией 2 ν ‖S‖_F² ≥ 0
    без необходимости отбрасывать транспонированный градиент (∇u)^T -/
theorem conformal_symmetric_stress_coercivity
    (nu phi_sq : ℝ) (G : GradMatrix3)
    (hnu_pos : 0 < nu) (hphi_ge_one : 1 ≤ phi_sq) :
    2 * nu * frobeniusNormSq (strainTensor G) ≤
      tensorDoubleDot (conformalViscousStressTensor nu phi_sq G) G ∧
    0 ≤ tensorDoubleDot (conformalViscousStressTensor nu phi_sq G) G := by
  have h_id : tensorDoubleDot (conformalViscousStressTensor nu phi_sq G) G =
      2 * nu * phi_sq * frobeniusNormSq (strainTensor G) := by
    unfold tensorDoubleDot conformalViscousStressTensor frobeniusNormSq strainTensor
    simp only [sum_fin3]
    ring
  have h_norm_nonneg : 0 ≤ frobeniusNormSq (strainTensor G) := by
    unfold frobeniusNormSq
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have h_nu_nonneg : 0 ≤ 2 * nu := by linarith
  rw [h_id]
  refine ⟨?_, ?_⟩
  · have h_mul : 2 * nu * 1 ≤ 2 * nu * phi_sq := mul_le_mul_of_nonneg_left hphi_ge_one h_nu_nonneg
    nlinarith
  · positivity

-- ============================================================================
-- 3. НЕТРИВИАЛЬНЫЙ СВИДЕТЕЛЬ КОЭРЦИТИВНОСТИ ТЕНЗОРА ДЕФОРМАЦИЙ
-- ============================================================================

/-- ЯВНЫЙ СВИДЕТЕЛЬ ДЛЯ СДВИГОВОГО ВИХРЕВОГО ПОТОКА:
    Для градиента сдвига G₀₁ = 2, G₁₀ = 0 (чистый сдвиг) ‖S‖_F² = 2,
    а при φ² = 1 + ln 2 и ν = 1 мощность диссипации равна 4 (1 + ln 2) ≥ 4 без sorry -/
theorem witness_symmetric_strain_dissipation :
    ∃ (G : GradMatrix3),
      frobeniusNormSq (strainTensor G) = 2 ∧
      tensorDoubleDot (conformalViscousStressTensor 1 (1 + Real.log 2) G) G = 4 * (1 + Real.log 2) := by
  let G : GradMatrix3 := fun i j ↦ if i = 0 ∧ j = 1 then 2 else 0
  refine ⟨G, ?_, ?_⟩
  · unfold frobeniusNormSq strainTensor
    simp only [sum_fin3]
    dsimp [G]
    norm_num
  · unfold tensorDoubleDot conformalViscousStressTensor strainTensor
    simp only [sum_fin3]
    dsimp [G]
    norm_num
    ring

end NavierStokesSymmetricStrain

#print axioms NavierStokesSymmetricStrain.strain_double_dot_grad_eq_norm_sq
#print axioms NavierStokesSymmetricStrain.conformal_symmetric_stress_coercivity
#print axioms NavierStokesSymmetricStrain.witness_symmetric_strain_dissipation
#eval IO.println "⚙️ МОДУЛЬ СИММЕТРИЧНОГО ТЕНЗОРА ДЕФОРМАЦИЙ S_ij (Π : ∇u = 2νφ²‖S‖_F²) ВЕРИФИЦИРОВАН БЕЗ SORRY!"
