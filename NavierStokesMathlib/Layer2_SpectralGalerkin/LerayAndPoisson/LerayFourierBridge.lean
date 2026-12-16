import NavierStokesMathlib.Layer2_SpectralGalerkin.LerayAndPoisson.LerayProjectorConstructive
import NavierStokesMathlib.Layer2_SpectralGalerkin.LerayAndPoisson.SpectralPoissonSolver

open Real Finset BigOperators

namespace NavierStokesLerayFourierBridge

open NavierStokesSpectralPoissonWitness

/-- Синус-мода Фурье на кубе [0, L]³ -/
noncomputable def fourierSinMode (L : ℝ) (k : Mode3) (x : Vec3) : ℝ :=
  Real.sin (phaseAngle L k x)

/-- Спектральный коэффициент поправки давления для i-й компоненты проектора Лере:
    p̂_{k, i} = (d̂_k · ξ_{k, i}) / |ξ_k|² при k ≠ 0, и 0 при k = 0 -/
noncomputable def spectralPressureGradCoeff
    (L : ℝ) (v : Vec3 → Vec3) (k : Mode3) (i : Fin 3) : ℝ :=
  if k = 0 then 0 else
    (fourierDivCoeff L v k * waveVec L k i) / laplaceEigenval L k

/-- Спектральное представление проектора Лере в пространстве коэффициентов Фурье:
    вычитает из v_i(x) синус-ряд градиента давления с коэффициентами `spectralPressureGradCoeff` -/
noncomputable def fourierLerayProj
    (L : ℝ) (v : Vec3 → Vec3) (x : Vec3) (i : Fin 3) : ℝ :=
  v x i - ∑' k : Mode3, spectralPressureGradCoeff L v k i * fourierSinMode L k x

/-- ЛЕММА 1 (Спектральное представление градиента потенциала давления):
    Частная производная ∂_i (spectralPoissonSolver L v)(x) совпадает с синус-рядом
    коэффициентов `spectralPressureGradCoeff` -/
theorem grad_spectralPoissonSolver_eq_fourier_series
    (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (hv : SpectralH2Divergence L v) (x : Vec3) (i : Fin 3) :
    NavierStokesLerayConstructive.gradScalar (spectralPoissonSolver L v) x i =
      ∑' k : Mode3, spectralPressureGradCoeff L v k i * fourierSinMode L k x := by
  unfold NavierStokesLerayConstructive.gradScalar
  change partialDeriv i (spectralPoissonSolver L v) x = _
  rw [partialDeriv_spectralPoissonSolver L hL v hv i x]
  refine tsum_congr (fun k => ?_)
  by_cases hk : k = 0
  · simp [hk, spectralPressureGradCoeff]
  · simp only [hk, ↓reduceIte, spectralPressureGradCoeff, fourierSinMode]
    ring

/-- ГЛАВНАЯ ТЕОРЕМА МОСТА (Эквивалентность физического и фурье-спектрального проекторов Лере):
    Для любого поля v с H²-регулярностью дивергенции оператор `explicitLerayProj`,
    построенный по `spectralCubePoissonSolver`, поточечно тождествен `fourierLerayProj` -/
theorem explicitLeray_eq_fourierLeray
    (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (hv : SpectralH2Divergence L v) (x : Vec3) (i : Fin 3) :
    NavierStokesLerayConstructive.explicitLerayProj (spectralPoissonSolver L) v x i =
      fourierLerayProj L v x i := by
  unfold NavierStokesLerayConstructive.explicitLerayProj fourierLerayProj
  rw [grad_spectralPoissonSolver_eq_fourier_series L hL v hv x i]

/-- СЛЕДСТВИЕ 1 (Абсолютная суммируемость градиентной поправки Лере в пространстве Фурье):
    Ряд коэффициентов поправки давления сходится абсолютно при hv : SpectralH2Divergence L v -/
theorem summable_spectralPressureGradCoeff
    (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (hv : SpectralH2Divergence L v) (i : Fin 3) :
    Summable (fun k : Mode3 => |spectralPressureGradCoeff L v k i|) := by
  have h_abs := summable_abs_fourierDivCoeff L v hv
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
    (h_abs.mul_left (L / (2 * Real.pi)))
  by_cases hk : k = 0
  · simp [spectralPressureGradCoeff, hk]; positivity
  · simp only [spectralPressureGradCoeff, hk, ↓reduceIte]
    have h_b := coeff_mul_wave_le_bound L hL v k hk i
    have h_eq : |(fourierDivCoeff L v k * waveVec L k i) / laplaceEigenval L k| =

        |fourierDivCoeff L v k / laplaceEigenval L k| * |waveVec L k i| := by
      rw [mul_div_right_comm, abs_mul]
    rw [h_eq]
    exact h_b

/-- СЛЕДСТВИЕ 2 (Соленоидальность спектрального проектора `fourierLerayProj` на кубе [0, L]³):
    Следует напрямую из моста `explicitLeray_eq_fourierLeray` и `spectralLeray_projects_to_solenoidal` -/
theorem fourierLeray_projects_to_solenoidal
    (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (hv_c1 : ContDiff ℝ 1 v) (hv_h2 : SpectralH2Divergence L v)
    (x : Vec3) (hx : x ∈ Cube3 L) :
    NavierStokesLerayConstructive.div (fourierLerayProj L v) x = 0 := by
  have h_fn : fourierLerayProj L v =
      NavierStokesLerayConstructive.explicitLerayProj (spectralPoissonSolver L) v := by
    ext y j
    exact (explicitLeray_eq_fourierLeray L hL v hv_h2 y j).symm
  rw [h_fn]
  exact NavierStokesLerayConstructive.spectralLeray_projects_to_solenoidal L hL v hv_c1 hv_h2 x hx

/-- СЛЕДСТВИЕ 3 (Обнуление коэффициентов поправки давления на соленоидальных полях) -/
theorem spectralPressureGradCoeff_eq_zero_of_solenoidal
    (L : ℝ) (v : Vec3 → Vec3)
    (h_div : ∀ x ∈ Cube3 L, NavierStokesSpectralPoissonWitness.div v x = 0)
    (k : Mode3) (i : Fin 3) :
    spectralPressureGradCoeff L v k i = 0 := by
  unfold spectralPressureGradCoeff
  split_ifs
  · rfl
  · rw [fourierDivCoeff_zero_of_solenoidal L v h_div k, zero_mul, zero_div]

/-- Вспомогательное тождество: определения `div` в обоих модулях совпадают по определению (`rfl`) -/
lemma div_constructive_eq_witness (w : Vec3 → Vec3) (x : Vec3) :
    NavierStokesLerayConstructive.div w x = NavierStokesSpectralPoissonWitness.div w x :=
  rfl

/-- СЛЕДСТВИЕ 4 (Идемпотентность фурье-спектрального проектора Лере):
    ℙ_Fourier(ℙ_Fourier(v)) = ℙ_Fourier(v) для любого C¹-поля v с H²-регулярностью дивергенции -/
theorem fourierLeray_idem
    (L : ℝ) (hL : 0 < L) (v : Vec3 → Vec3)
    (hv_c1 : ContDiff ℝ 1 v) (hv_h2 : SpectralH2Divergence L v)
    (x : Vec3) (i : Fin 3) :
    fourierLerayProj L (fourierLerayProj L v) x i = fourierLerayProj L v x i := by
  have h_div : ∀ y ∈ Cube3 L,
      NavierStokesSpectralPoissonWitness.div (fourierLerayProj L v) y = 0 := by
    intro y hy
    rw [← div_constructive_eq_witness]
    exact fourierLeray_projects_to_solenoidal L hL v hv_c1 hv_h2 y hy
  have h_coeff : ∀ k : Mode3,
      spectralPressureGradCoeff L (fourierLerayProj L v) k i = 0 :=
    fun k => spectralPressureGradCoeff_eq_zero_of_solenoidal L (fourierLerayProj L v) h_div k i
  calc fourierLerayProj L (fourierLerayProj L v) x i
      = fourierLerayProj L v x i -
          ∑' k : Mode3, spectralPressureGradCoeff L (fourierLerayProj L v) k i * fourierSinMode L k x := rfl
    _ = fourierLerayProj L v x i - ∑' k : Mode3, 0 * fourierSinMode L k x := by
          simp only [h_coeff]
    _ = fourierLerayProj L v x i := by
          simp

end NavierStokesLerayFourierBridge

#print axioms NavierStokesLerayFourierBridge.explicitLeray_eq_fourierLeray
#print axioms NavierStokesLerayFourierBridge.fourierLeray_projects_to_solenoidal
#print axioms NavierStokesLerayFourierBridge.fourierLeray_idem
