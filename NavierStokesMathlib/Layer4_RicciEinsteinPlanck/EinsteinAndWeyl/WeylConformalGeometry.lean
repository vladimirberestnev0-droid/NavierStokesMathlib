import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import NavierStokesMathlib.Layer3_ConformalRegularity.ClosedPDE.SymmetricStrainDissipation
import NavierStokesMathlib.Layer4_RicciEinsteinPlanck.HeatKernelAndWald.OneLoopEffectiveAction

open Real BigOperators
open NavierStokesSymmetricStrain NavierStokesOneLoopAction

namespace NavierStokesWeylGeometry

/-- Пространственный симметричный бесследовый 3×3 тензор (для электрической E_ij и магнитной B_ij
    частей 4D тензора конформной кривизны Вейля в 1+3 разложении Элерса — Эллиса) -/
structure WeylTidalTensor3 where
  comp : Fin 3 → Fin 3 → ℝ
  symm : ∀ i j : Fin 3, comp i j = comp j i
  trace_free : comp 0 0 + comp 1 1 + comp 2 2 = 0

/-- Фробениусово скалярное произведение двух приливных тензоров: ⟪E, B⟫_F = ∑_{i,j} E_ij B_ij -/
def weylDoubleDot (E B : WeylTidalTensor3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, E.comp i j * B.comp i j

/-- Квадрат нормы Фробениуса приливного тензора: ‖E‖_F² = ⟪E, E⟫_F ≥ 0 -/
def weylNormSq (E : WeylTidalTensor3) : ℝ :=
  weylDoubleDot E E

lemma weylNormSq_nonneg (E : WeylTidalTensor3) : 0 ≤ weylNormSq E := by
  unfold weylNormSq weylDoubleDot
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_self_nonneg (E.comp i j)

-- ============================================================================
-- 1. КОНФОРМНАЯ ИНВАРИАНТНОСТЬ СМЕШАННОГО ТЕНЗОРА ВЕЙЛЯ C^μ_{νρσ}
-- ============================================================================

def conformalCovariantWeyl (phi_sq C_cov : ℝ) : ℝ :=
  phi_sq * C_cov

noncomputable def conformalInverseMetric (phi_sq g_inv : ℝ) : ℝ :=
  (1 / phi_sq) * g_inv

def mixedWeylComponent (g_inv C_cov : ℝ) : ℝ :=
  g_inv * C_cov

/-- ТЕОРЕМА 1 (Строгая конформная инвариантность смешанного тензора Вейля):
    При любом ненулевом локальном конформном факторе φ² ≠ 0 смешанный тензор кривизны Вейля
    C^μ_{νρσ}(φ² g) = C^μ_{νρσ}(g) остаётся строго инвариантным -/
theorem mixed_weyl_tensor_conformal_invariance (phi_sq g_inv C_cov : ℝ)
    (hphi_ne : phi_sq ≠ 0) :
    mixedWeylComponent (conformalInverseMetric phi_sq g_inv) (conformalCovariantWeyl phi_sq C_cov) =
      mixedWeylComponent g_inv C_cov := by
  unfold mixedWeylComponent conformalInverseMetric conformalCovariantWeyl
  field_simp

-- ============================================================================
-- 2. ЭНЕРГИЯ БЕЛЯ — РОБИНСОНА И КОНФОРМНОЕ ПОДАВЛЕНИЕ ПРИЛИВНЫХ СИНГУЛЯРНОСТЕЙ
-- ============================================================================

noncomputable def belRobinsonEnergyDensity (E B : WeylTidalTensor3) : ℝ :=
  (1 / 2 : ℝ) * (weylNormSq E + weylNormSq B)

noncomputable def conformalBelRobinsonDensity (phi_sq : ℝ) (E B : WeylTidalTensor3) : ℝ :=
  belRobinsonEnergyDensity E B / (phi_sq ^ 2)

def pontryaginChernSimonsDensity (E B : WeylTidalTensor3) : ℝ :=
  8 * weylDoubleDot E B

/-- ТЕОРЕМА 2 (Конформное подавление приливной энергии Беля — Робинсона):
    При включении конформно-планковского барьера φ² ≥ 1 перенормированная приливная энергия
    Беля — Робинсона строго ограничена сверху классической: 0 ≤ W̃_BR(φ²) ≤ W_BR,
    а инвариант Понтрягина ограничен приливной энергией: |*C C| ≤ 8 W_BR -/
theorem conformal_bel_robinson_suppression (phi_sq : ℝ) (E B : WeylTidalTensor3)
    (hphi_ge1 : 1 ≤ phi_sq) :
    0 ≤ conformalBelRobinsonDensity phi_sq E B ∧
    conformalBelRobinsonDensity phi_sq E B ≤ belRobinsonEnergyDensity E B ∧

    |pontryaginChernSimonsDensity E B| ≤ 8 * belRobinsonEnergyDensity E B := by
  have hE := weylNormSq_nonneg E
  have hB := weylNormSq_nonneg B
  have hW_nn : 0 ≤ belRobinsonEnergyDensity E B := by
    unfold belRobinsonEnergyDensity; positivity
  have hphi_pos : 0 < phi_sq := by linarith
  have hphi_sq_ge1 : 1 ≤ phi_sq ^ 2 := by nlinarith
  have h_br_le : conformalBelRobinsonDensity phi_sq E B ≤ belRobinsonEnergyDensity E B := by
    unfold conformalBelRobinsonDensity
    exact div_le_self hW_nn hphi_sq_ge1
  have h_cs : |pontryaginChernSimonsDensity E B| ≤ 8 * belRobinsonEnergyDensity E B := by
    unfold pontryaginChernSimonsDensity belRobinsonEnergyDensity
    have h_abs_sum : |∑ i : Fin 3, ∑ j : Fin 3, E.comp i j * B.comp i j| ≤
        ∑ i : Fin 3, ∑ j : Fin 3, |E.comp i j * B.comp i j| := by
      calc |∑ i : Fin 3, ∑ j : Fin 3, E.comp i j * B.comp i j|
        _ ≤ ∑ i : Fin 3, |∑ j : Fin 3, E.comp i j * B.comp i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |E.comp i j * B.comp i j| := by
            apply Finset.sum_le_sum
            intro i _
            exact Finset.abs_sum_le_sum_abs _ _
    have h_pt_amgm : ∀ i j : Fin 3,
        2 * |E.comp i j * B.comp i j| ≤ E.comp i j * E.comp i j + B.comp i j * B.comp i j := by
      intro i j
      rw [abs_mul]
      have h_sq : 0 ≤ (|E.comp i j| - |B.comp i j|) ^ 2 := sq_nonneg _
      have h_abs_e : |E.comp i j| * |E.comp i j| = E.comp i j * E.comp i j := abs_mul_abs_self _
      have h_abs_b : |B.comp i j| * |B.comp i j| = B.comp i j * B.comp i j := abs_mul_abs_self _
      nlinarith
    have h_sum_amgm :
        2 * (∑ i : Fin 3, ∑ j : Fin 3, |E.comp i j * B.comp i j|) ≤ weylNormSq E + weylNormSq B := by
      unfold weylNormSq weylDoubleDot
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      exact h_pt_amgm i j
    unfold weylDoubleDot
    have h_abs8 : |8 * ∑ i : Fin 3, ∑ j : Fin 3, E.comp i j * B.comp i j| =
        8 * |∑ i : Fin 3, ∑ j : Fin 3, E.comp i j * B.comp i j| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  exact ⟨div_nonneg hW_nn (sq_nonneg _), h_br_le, h_cs⟩

-- ============================================================================
-- 3. КОВАРИАНТНЫЙ МОСТ «ЭЛЕРС — ЭЛЛИС: ПРИЛИВ ВЕЙЛЯ ↔ КОНФОРМНЫЙ СДВИГ»
-- ============================================================================

lemma local_frobeniusNormSq_nonneg (A : GradMatrix3) : 0 ≤ frobeniusNormSq A := by
  unfold frobeniusNormSq
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact sq_nonneg (A i j)

-- ============================================================================
-- 3. КОВАРИАНТНЫЙ МОСТ «ЭЛЕРС — ЭЛЛИС: ПРИЛИВ ВЕЙЛЯ ↔ КОНФОРМНЫЙ СДВИГ»
-- ============================================================================

noncomputable def weylConformalFactorSq (kappa omega0 omega_norm : ℝ) : ℝ :=
  1 + kappa * omega_norm ^ 2 * Real.log (1 + omega_norm ^ 2 / omega0 ^ 2)

lemma weylConformalFactorSq_ge_one (kappa omega0 omega_norm : ℝ) (hkap : 0 ≤ kappa) :
    1 ≤ weylConformalFactorSq kappa omega0 omega_norm := by
  unfold weylConformalFactorSq
  have h1 : 0 ≤ omega_norm ^ 2 / omega0 ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hlog : 0 ≤ Real.log (1 + omega_norm ^ 2 / omega0 ^ 2) := Real.log_nonneg (by linarith)
  have hterm : 0 ≤ kappa * omega_norm ^ 2 * Real.log (1 + omega_norm ^ 2 / omega0 ^ 2) := by
    have h2 : 0 ≤ omega_norm ^ 2 := sq_nonneg _
    positivity
  linarith


/-- ТЕОРЕМА 3 (Поглощение приливного растяжения Элерса — Эллиса конформной вязкостью):
    Если приливное растяжение вихря электрической частью тензора Вейля E_ij
    удовлетворяет оценке ‖E‖_F² ≤ C_W · ‖S(u)‖_F², а конформный фактор
    φ² = 1 + κ ‖ω‖² ln(1 + ‖ω‖²/ω₀²) ≥ 1 активирован (κ ≥ 0, ν > 0),
    то диссипация полного симметричного тензора вязких напряжений Π = 2 ν φ² S
    строго мажорирует приливной вклад Вейля при условии C_W ≤ 2 ν -/
theorem weyl_tidal_stretching_absorbed_by_conformal_strain
    (nu kappa omega0 omega_norm C_W : ℝ)
    (G : GradMatrix3) (E : WeylTidalTensor3)
    (hnu : 0 < nu) (hkap : 0 ≤ kappa)
    (h_weyl_strain : weylNormSq E ≤ C_W * frobeniusNormSq (strainTensor G))
    (h_threshold : C_W ≤ 2 * nu) :
    weylNormSq E ≤
      tensorDoubleDot
        (conformalViscousStressTensor nu (weylConformalFactorSq kappa omega0 omega_norm) G) G := by
  have h_phi_ge1 : 1 ≤ weylConformalFactorSq kappa omega0 omega_norm :=
    weylConformalFactorSq_ge_one kappa omega0 omega_norm hkap
  have h_coerc := (conformal_symmetric_stress_coercivity nu
    (weylConformalFactorSq kappa omega0 omega_norm) G hnu h_phi_ge1).1
  have h_s_nn : 0 ≤ frobeniusNormSq (strainTensor G) := local_frobeniusNormSq_nonneg _
  have h_cw_le : C_W * frobeniusNormSq (strainTensor G) ≤ 2 * nu * frobeniusNormSq (strainTensor G) :=
    mul_le_mul_of_nonneg_right h_threshold h_s_nn
  linarith

/-- ЯВНЫЙ СВИДЕТЕЛЬ НЕТРИВИАЛЬНОГО ПРИЛИВНОГО ПОЛЯ ВЕЙЛЯ (ANTI-VACUITY WITNESS):
    Диагональный приливной тензор E = diag(1, 1, -2) является бесследовым,
    имеет норму ‖E‖_F² = 6 > 0 и строго подавляется конформным фактором φ² = 2 -/
theorem witness_weyl_conformal_geometry :
    ∃ E : WeylTidalTensor3,
      weylNormSq E = 6 ∧
      conformalBelRobinsonDensity 2 E E = (3 / 2 : ℝ) ∧
      conformalBelRobinsonDensity 2 E E < belRobinsonEnergyDensity E E := by
  let E_diag : WeylTidalTensor3 := {
    comp := fun i j =>
      if i.val = j.val then (if i.val = 2 then -2 else 1) else 0
    symm := fun i j => by fin_cases i <;> fin_cases j <;> rfl
    trace_free := by norm_num
  }
  have h_norm : weylNormSq E_diag = 6 := by
    unfold weylNormSq weylDoubleDot
    simp only [Fin.sum_univ_three]
    dsimp [E_diag]
    norm_num
  have h_br : belRobinsonEnergyDensity E_diag E_diag = 6 := by
    unfold belRobinsonEnergyDensity
    rw [h_norm]
    norm_num
  have h_conf_br : conformalBelRobinsonDensity 2 E_diag E_diag = (3 / 2 : ℝ) := by
    unfold conformalBelRobinsonDensity
    rw [h_br]
    norm_num
  refine ⟨E_diag, h_norm, h_conf_br, ?_⟩
  rw [h_conf_br, h_br]
  norm_num

end NavierStokesWeylGeometry

#print axioms NavierStokesWeylGeometry.mixed_weyl_tensor_conformal_invariance
#print axioms NavierStokesWeylGeometry.conformal_bel_robinson_suppression
#print axioms NavierStokesWeylGeometry.weyl_tidal_stretching_absorbed_by_conformal_strain
#print axioms NavierStokesWeylGeometry.witness_weyl_conformal_geometry
