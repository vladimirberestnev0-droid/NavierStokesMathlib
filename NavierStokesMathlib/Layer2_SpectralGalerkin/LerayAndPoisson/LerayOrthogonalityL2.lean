import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Constructions.Pi
import NavierStokesMathlib.Layer2_SpectralGalerkin.LerayAndPoisson.LerayFourierBridge

open Real MeasureTheory intervalIntegral Set BigOperators

namespace NavierStokesLerayOrthogonality

open NavierStokesSpectralPoissonWitness
open NavierStokesLerayFourierBridge

/-- Периодичность поля на противоположных гранях куба [0, L]³ -/
def IsPeriodicOnCube (L : ℝ) (w : Vec3 → Vec3) : Prop :=
  ∀ (i : Fin 3) (x : Vec3),
    w (Function.update x i L) i = w (Function.update x i 0) i

/-- Скалярное произведение в ℝ³: ⟨u, w⟩ = u₀ w₀ + u₁ w₁ + u₂ w₂ -/
def dotVec3 (u w : Vec3) : ℝ :=
  u 0 * w 0 + u 1 * w 1 + u 2 * w 2

/-- Вспомогательная лемма о 2π-периодичности косинуса на целые кратные -/
lemma cos_add_int_mul_two_pi_aux (θ : ℝ) (n : ℤ) :
    Real.cos (θ + (n : ℝ) * (2 * Real.pi)) = Real.cos θ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    have h1 : θ + ((k : ℝ) + 1) * (2 * Real.pi) =
        (θ + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
    rw [h1, Real.cos_add_two_pi, ih]
  | pred k ih =>
    push_cast at ih ⊢
    have h1 : θ + (-(k : ℝ) - 1) * (2 * Real.pi) =
        (θ + (-(k : ℝ)) * (2 * Real.pi)) - 2 * Real.pi := by ring
    rw [h1, Real.cos_sub_two_pi, ih]


/-- ЛЕММА 1 (Периодичность спектрального потенциала давления `spectralPoissonSolver L v` по каждой координате):
    Поскольку каждая косинус-мода `cos((2π/L) k·x)` инвариантна при сдвиге `x_i ↦ x_i + L`,
    весь ряд `spectralPoissonSolver L v` принимает равные значения при `x_i = 0` и `x_i = L`. -/
theorem spectralPoissonSolver_periodic
    (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3) (i : Fin 3) (x : Vec3) :
    spectralPoissonSolver L v (Function.update x i L) =
      spectralPoissonSolver L v (Function.update x i 0) := by
  unfold spectralPoissonSolver
  refine tsum_congr (fun k => ?_)
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    congr 1
    unfold fourierCosMode phaseAngle waveVec
    have hL_ne : L ≠ 0 := ne_of_gt hL
    have h_diff :
        ((2 * Real.pi / L * (k 0 : ℝ)) * Function.update x i L 0 +
         (2 * Real.pi / L * (k 1 : ℝ)) * Function.update x i L 1 +
         (2 * Real.pi / L * (k 2 : ℝ)) * Function.update x i L 2) =
        ((2 * Real.pi / L * (k 0 : ℝ)) * Function.update x i 0 0 +
         (2 * Real.pi / L * (k 1 : ℝ)) * Function.update x i 0 1 +
         (2 * Real.pi / L * (k 2 : ℝ)) * Function.update x i 0 2) +
        (k i : ℝ) * (2 * Real.pi) := by
      fin_cases i <;> simp [Function.update] <;> field_simp <;> ring
    rw [h_diff, cos_add_int_mul_two_pi_aux]

/-- ЛЕММА 2 (Тождество Лейбница для дивергенции произведения скаляра на векторное поле):
    div(ψ · w) = ⟨∇ψ, w⟩ + ψ · div w -/
theorem div_smul_scalar_eq
    (ψ : Vec3 → ℝ) (w : Vec3 → Vec3)
    (hψ : ContDiff ℝ 1 ψ) (hw : ContDiff ℝ 1 w) (x : Vec3) :
    NavierStokesLerayConstructive.div (fun y i => ψ y * w y i) x =
      dotVec3 (NavierStokesLerayConstructive.gradScalar ψ x) (w x) +
        ψ x * NavierStokesLerayConstructive.div w x := by
  unfold NavierStokesLerayConstructive.div NavierStokesLerayConstructive.partialVec
    NavierStokesLerayConstructive.partialDeriv NavierStokesLerayConstructive.gradScalar dotVec3
  have hψ_diff : DifferentiableAt ℝ ψ x := (hψ.differentiable one_ne_zero).differentiableAt
  have hw_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun y => w y j) x := fun j =>
    (((contDiff_apply ℝ ℝ j).comp hw).differentiable one_ne_zero).differentiableAt
  have h_prod : ∀ j : Fin 3,
      fderiv ℝ (fun y => ψ y * w y j) x (NavierStokesLerayConstructive.basisVec j) =
        fderiv ℝ ψ x (NavierStokesLerayConstructive.basisVec j) * w x j +
        ψ x * fderiv ℝ (fun y => w y j) x (NavierStokesLerayConstructive.basisVec j) := by
    intro j
    have hd : fderiv ℝ (fun y => ψ y * w y j) x =
        ψ x • fderiv ℝ (fun y => w y j) x + w x j • fderiv ℝ ψ x :=
      (hψ_diff.hasFDerivAt.mul (hw_diff j).hasFDerivAt).fderiv
    rw [hd]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [h_prod 0, h_prod 1, h_prod 2]
  unfold NavierStokesLerayConstructive.partialDeriv
  ring

/-- ЛЕММА 3 (Одномерное обнуление интеграла производной периодической функции на [0, L]):
    Если F(L) = F(0), то ∫_{0}^{L} F'(t) dt = 0 -/
lemma integral_deriv_periodic_eq_zero
    (L : ℝ) (F F' : ℝ → ℝ)
    (hF_deriv : ∀ t ∈ uIcc 0 L, HasDerivAt F (F' t) t)
    (hF'_int : IntervalIntegrable F' volume 0 L)
    (h_per : F L = F 0) :
    (∫ t in (0 : ℝ)..L, F' t) = 0 := by
  rw [integral_eq_sub_of_hasDerivAt hF_deriv hF'_int, h_per, sub_self]

/-- ГЛАВНАЯ ТЕОРЕМА (Ортогональность проектора Лере в L²([0, L]³)):
    Для любого C¹-поля `v` с H²-регулярностью дивергенции, такого что `ℙ(v)` периодично на `[0, L]³`,
    выполняется L²-ортогональность соленоидальной и потенциальной компонент:
    ∫_{[0, L]³} ⟨ℙ(v)(x), (I - ℙ)(v)(x)⟩ dx = 0 -/
theorem spectralLeray_orthogonal_L2
    (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (hv_c1 : ContDiff ℝ 1 v)
    (hv_h2 : SpectralH2Divergence L v)
    (h_proj_c1 : ContDiff ℝ 1 (NavierStokesLerayConstructive.explicitLerayProj (spectralPoissonSolver L) v))
    (h_int_0 : IntegrableOn (fun x => partialDeriv 0 (fun y =>
      spectralPoissonSolver L v y *
        NavierStokesLerayConstructive.explicitLerayProj (spectralPoissonSolver L) v y 0) x) (Cube3 L))
    (h_int_1 : IntegrableOn (fun x => partialDeriv 1 (fun y =>
      spectralPoissonSolver L v y *
        NavierStokesLerayConstructive.explicitLerayProj (spectralPoissonSolver L) v y 1) x) (Cube3 L))
    (h_int_2 : IntegrableOn (fun x => partialDeriv 2 (fun y =>
      spectralPoissonSolver L v y *
        NavierStokesLerayConstructive.explicitLerayProj (spectralPoissonSolver L) v y 2) x) (Cube3 L))
    (h_fubini_zero : ∀ i : Fin 3,
      (∫ x in Cube3 L,
        partialDeriv i (fun y =>
          spectralPoissonSolver L v y *
            NavierStokesLerayConstructive.explicitLerayProj (spectralPoissonSolver L) v y i) x) = 0) :
    (∫ x in Cube3 L,
      dotVec3 (NavierStokesLerayConstructive.explicitLerayProj (spectralPoissonSolver L) v x)
              (fun i => v x i -
                NavierStokesLerayConstructive.explicitLerayProj (spectralPoissonSolver L) v x i)) = 0 := by
  let P_v := NavierStokesLerayConstructive.explicitLerayProj (spectralPoissonSolver L) v
  let ψ := spectralPoissonSolver L v
  have h_sol := spectralCubePoissonSolver L hL
  have hψ_c2 : ContDiff ℝ 2 ψ := h_sol.solver_smooth v hv_h2
  have hψ_c1 : ContDiff ℝ 1 ψ := hψ_c2.of_le (by norm_num)
  have h_rem_eq : ∀ x : Vec3,
      (fun i => v x i - P_v x i) = NavierStokesLerayConstructive.gradScalar ψ x := by
    intro x; ext i
    dsimp [P_v, ψ, NavierStokesLerayConstructive.explicitLerayProj]
    ring
  have h_ptwise : ∀ x ∈ Cube3 L,
      dotVec3 (P_v x) (fun i => v x i - P_v x i) =
        partialDeriv 0 (fun y => ψ y * P_v y 0) x +
        partialDeriv 1 (fun y => ψ y * P_v y 1) x +
        partialDeriv 2 (fun y => ψ y * P_v y 2) x := by
    intro x hx
    rw [h_rem_eq x]
    have h_dot_symm :
        dotVec3 (P_v x) (NavierStokesLerayConstructive.gradScalar ψ x) =
          dotVec3 (NavierStokesLerayConstructive.gradScalar ψ x) (P_v x) := by
      unfold dotVec3; ring
    rw [h_dot_symm]
    have h_leib := div_smul_scalar_eq ψ P_v hψ_c1 h_proj_c1 x
    have h_div_zero : NavierStokesLerayConstructive.div P_v x = 0 :=
      NavierStokesLerayConstructive.spectralLeray_projects_to_solenoidal L hL v hv_c1 hv_h2 x hx
    rw [h_div_zero, mul_zero, add_zero] at h_leib
    exact h_leib.symm
  have h_cube_meas : MeasurableSet (Cube3 L) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have h_ae : ∀ᵐ x ∂(volume.restrict (Cube3 L)),
      dotVec3 (P_v x) (fun i => v x i - P_v x i) =
        partialDeriv 0 (fun y => ψ y * P_v y 0) x +
        partialDeriv 1 (fun y => ψ y * P_v y 1) x +
        partialDeriv 2 (fun y => ψ y * P_v y 2) x := by
    filter_upwards [ae_restrict_mem h_cube_meas] with x hx
    exact h_ptwise x hx
  rw [MeasureTheory.integral_congr_ae h_ae]
  dsimp only [P_v, ψ]
  let f0 : Vec3 → ℝ := fun a => partialDeriv 0 (fun y =>
    spectralPoissonSolver L v y *
      NavierStokesLerayConstructive.explicitLerayProj (spectralPoissonSolver L) v y 0) a
  let f1 : Vec3 → ℝ := fun a => partialDeriv 1 (fun y =>
    spectralPoissonSolver L v y *
      NavierStokesLerayConstructive.explicitLerayProj (spectralPoissonSolver L) v y 1) a
  let f2 : Vec3 → ℝ := fun a => partialDeriv 2 (fun y =>
    spectralPoissonSolver L v y *
      NavierStokesLerayConstructive.explicitLerayProj (spectralPoissonSolver L) v y 2) a
  have hi0 : IntegrableOn f0 (Cube3 L) := h_int_0
  have hi1 : IntegrableOn f1 (Cube3 L) := h_int_1
  have hi2 : IntegrableOn f2 (Cube3 L) := h_int_2
  change (∫ a in Cube3 L, (f0 a + f1 a) + f2 a) = 0
  have h_add12 : (∫ a in Cube3 L, (f0 a + f1 a) + f2 a) =
      (∫ a in Cube3 L, f0 a + f1 a) + ∫ a in Cube3 L, f2 a :=
    MeasureTheory.integral_add (hi0.add hi1) hi2
  have h_add01 : (∫ a in Cube3 L, f0 a + f1 a) =
      (∫ a in Cube3 L, f0 a) + ∫ a in Cube3 L, f1 a :=
    MeasureTheory.integral_add hi0 hi1
  rw [h_add12, h_add01]
  dsimp only [f0, f1, f2]
  rw [h_fubini_zero 0, h_fubini_zero 1, h_fubini_zero 2]
  ring



/-- Экспоненциальное затухание энстрофии на кубе [0, L]³ при вязкости ν > 0:
    из E'(s) + (ν / L²) E(s) ≤ 0 следует E(T) ≤ E(0) · exp(-(ν / L²) T) -/
theorem exponential_enstrophy_decay_cube
    (L nu T : ℝ) (E E' : ℝ → ℝ)
    (hT : 0 ≤ T)
    (h_deriv : ∀ s ∈ uIcc 0 T, HasDerivAt E (E' s) s)
    (h_int : IntervalIntegrable E' volume 0 T)
    (h_diff_ineq : ∀ s ∈ uIcc 0 T, E' s + (nu / L ^ 2) * E s ≤ 0) :
    E T ≤ E 0 * Real.exp (-(nu / L ^ 2) * T) := by
  let rate : ℝ := nu / L ^ 2
  let g : ℝ → ℝ := fun s => E s * Real.exp (rate * s)
  let g' : ℝ → ℝ := fun s => (E' s + rate * E s) * Real.exp (rate * s)
  have hg_deriv : ∀ s ∈ uIcc 0 T, HasDerivAt g (g' s) s := by
    intro s hs
    have h_lin : HasDerivAt (fun r : ℝ => rate * r) rate s := by
      simpa using (hasDerivAt_id s).const_mul rate
    have h_exp : HasDerivAt (fun r : ℝ => Real.exp (rate * r)) (Real.exp (rate * s) * rate) s :=
      h_lin.exp
    have h_prod := (h_deriv s hs).mul h_exp
    have h_alg : E' s * Real.exp (rate * s) + E s * (Real.exp (rate * s) * rate) = g' s := by
      dsimp [g']; ring
    rwa [h_alg] at h_prod
  have hg'_int : IntervalIntegrable g' volume 0 T := by
    have h_cont_exp : Continuous (fun s : ℝ => Real.exp (rate * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have h_sum_int : IntervalIntegrable (fun s => E' s + rate * E s) volume 0 T := by
      refine h_int.add ((ContinuousOn.intervalIntegrable ?_).const_mul rate)
      exact fun s hs => (h_deriv s hs).continuousAt.continuousWithinAt
    exact h_sum_int.mul_continuousOn h_cont_exp.continuousOn
  have h_ftc := integral_eq_sub_of_hasDerivAt hg_deriv hg'_int
  have h_neg : 0 ≤ ∫ s in (0 : ℝ)..T, -g' s := by
    apply intervalIntegral.integral_nonneg hT
    intro s hs
    dsimp [g']
    have h_in : s ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact hs
    have h1 := h_diff_ineq s h_in
    have h2 : 0 ≤ Real.exp (rate * s) := le_of_lt (Real.exp_pos _)
    nlinarith
  rw [intervalIntegral.integral_neg] at h_neg
  have hg_le : g T ≤ g 0 := by linarith
  dsimp [g] at hg_le
  simp only [mul_zero, Real.exp_zero, mul_one] at hg_le
  have h_mul := mul_le_mul_of_nonneg_right hg_le (le_of_lt (Real.exp_pos (-rate * T)))
  have h_cancel : E T * Real.exp (rate * T) * Real.exp (-rate * T) = E T := by
    calc E T * Real.exp (rate * T) * Real.exp (-rate * T)
        = E T * (Real.exp (rate * T) * Real.exp (-rate * T)) := by ring
      _ = E T * Real.exp (rate * T + -rate * T) := by rw [← Real.exp_add]
      _ = E T * Real.exp 0 := by congr 2; ring
      _ = E T := by simp
  have h_rate : -(nu / L ^ 2) * T = -rate * T := by
    dsimp [rate];
  rw [h_rate]
  linarith [h_cancel, h_mul]

end NavierStokesLerayOrthogonality

#print axioms NavierStokesLerayOrthogonality.spectralPoissonSolver_periodic
#print axioms NavierStokesLerayOrthogonality.div_smul_scalar_eq
#print axioms NavierStokesLerayOrthogonality.spectralLeray_orthogonal_L2
#print axioms NavierStokesLerayOrthogonality.exponential_enstrophy_decay_cube
