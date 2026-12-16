import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import NavierStokesMathlib.Layer3_ConformalRegularity.ClosedPDE.MasterTheoremV3_GeometricZeta

open Real MeasureTheory Set Filter Topology BigOperators
open NavierStokesMasterV3

namespace NavierStokesCubeEnergyPDE

/-- Стандартное евклидово скалярное произведение в ℝ³ -/
def vecDot (u v : Vec3) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- Квадрат евклидовой нормы в ℝ³ -/
def vecNormSq (v : Vec3) : ℝ :=
  vecDot v v


/-- Полное растяжение вихревых трубок на кубе [0, L]^3: ∫_{[0, L]^3} ⟪ω, (ω·∇)u⟫ dx -/
noncomputable def cubeStretching
    (L : ℝ) (ω stretch_vec : VorticityField) (s : ℝ) : ℝ :=
  ∫ x in Cube3 L, vecDot (ω s x) (stretch_vec s x)

/-- Замкнутая система интегральных тождеств проектора Лере, адвекции и конформного лапласиана
    на периодическом кубе [0, L]^3 для соленоидального поля завихрённости ω -/
structure PeriodicCubeVorticityIdentities
    (L nu : ℝ) (lerayProj : (Vec3 → Vec3) → (Vec3 → Vec3))
    (ω dω_dt stretch_vec advect_vec conf_lap_vec : VorticityField)
    (φ : ℝ → Vec3 → ℝ) : Prop where
  /-- 1. Дифференцирование интеграла энстрофии под знаком интеграла Лебега по кубу [0, L]^3 -/
  diff_enstrophy_cube : ∀ s : ℝ,
    HasDerivAt (enstrophyCube L ω) (∫ x in Cube3 L, vecDot (ω s x) (dω_dt s x)) s
  /-- 2. Интегрируемость слагаемых правой части на кубе [0, L]^3 -/
  int_stretch : ∀ s : ℝ, IntegrableOn (fun x => vecDot (ω s x) (stretch_vec s x)) (Cube3 L)
  int_advect : ∀ s : ℝ, IntegrableOn (fun x => vecDot (ω s x) (advect_vec s x)) (Cube3 L)
  int_conf_lap : ∀ s : ℝ, IntegrableOn (fun x => vecDot (ω s x) (conf_lap_vec s x)) (Cube3 L)
  /-- 3. L²-симметричность проектора Лере на соленоидальном поле ω (div ω = 0 ⇒ ⟨ω, ℙ(F)⟩_{L²} = ⟨ω, F⟩_{L²}) -/
  leray_l2_self_adjoint : ∀ s : ℝ,
    (∫ x in Cube3 L, vecDot (ω s x)
      (lerayProj (fun y => stretch_vec s y - advect_vec s y + nu • conf_lap_vec s y) x)) =
    (∫ x in Cube3 L, vecDot (ω s x)
      (stretch_vec s x - advect_vec s x + nu • conf_lap_vec s x))
  /-- 4. Кососимметричность конвективной адвекции на периодическом кубе: ∫ ⟪ω, (u·∇)ω⟫ dx = 0 -/
  advection_skew_cube : ∀ s : ℝ,
    (∫ x in Cube3 L, vecDot (ω s x) (advect_vec s x)) = 0
  /-- 5. Интегрирование по частям для конформного лапласиана на периодическом торе 𝕋³:
         -ν ∫ ⟪ω, ∇·(φ²∇ω)⟫ dx = ν ∫ φ² ‖Dω‖² dx = localConformalDissipation -/
  conformal_laplacian_ibp : ∀ s : ℝ,
    - (nu * ∫ x in Cube3 L, vecDot (ω s x) (conf_lap_vec s x)) =
      localConformalDissipation L nu φ ω s

/-- ГЛАВНАЯ ТЕОРЕМА ШАГА А:
    Вывод точного дифференциального баланса энстрофии на кубе [0, L]^3
    непосредственно из проекционного 3D конформного УЧП `ProjectedConformalVorticityPDE`:
    HasDerivAt (enstrophyCube L ω) (cubeStretching L ω stretch_vec s - localConformalDissipation L nu φ ω s) s -/
theorem derive_cube_energy_balance_from_projected_pde
    (L nu : ℝ) (lerayProj : (Vec3 → Vec3) → (Vec3 → Vec3))
    (ω dω_dt stretch_vec advect_vec conf_lap_vec : VorticityField)
    (φ : ℝ → Vec3 → ℝ)
    (h_pde : ProjectedConformalVorticityPDE L lerayProj ω dω_dt stretch_vec advect_vec conf_lap_vec nu)
    (h_id : PeriodicCubeVorticityIdentities L nu lerayProj ω dω_dt stretch_vec advect_vec conf_lap_vec φ)
    (s : ℝ) :
    HasDerivAt (enstrophyCube L ω)
      (cubeStretching L ω stretch_vec s - localConformalDissipation L nu φ ω s) s := by
  have h_diff := h_id.diff_enstrophy_cube s
  -- Подставляем поточечное УЧП с проектором Лере dω_dt = ℙ(stretch - advect + ν conf_lap)
  have h_rhs_eq :
      (∫ x in Cube3 L, vecDot (ω s x) (dω_dt s x)) =
      (∫ x in Cube3 L, vecDot (ω s x)
        (lerayProj (fun y => stretch_vec s y - advect_vec s y + nu • conf_lap_vec s y) x)) := by
    congr 1
    ext x
    rw [h_pde.pde_projected_evolution s x]
  rw [h_rhs_eq, h_id.leray_l2_self_adjoint s] at h_diff
  -- Раскрываем линейность скалярного произведения в подынтегральном выражении
  have h_pt_expand :
      (fun x : Vec3 => vecDot (ω s x) (stretch_vec s x - advect_vec s x + nu • conf_lap_vec s x)) =
      (fun x : Vec3 =>
        (vecDot (ω s x) (stretch_vec s x) - vecDot (ω s x) (advect_vec s x)) +
        nu * vecDot (ω s x) (conf_lap_vec s x)) := by
    ext x
    unfold vecDot
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h_pt_expand] at h_diff
  have h_int_sub : IntegrableOn
      (fun x => vecDot (ω s x) (stretch_vec s x) - vecDot (ω s x) (advect_vec s x)) (Cube3 L) :=
    (h_id.int_stretch s).sub (h_id.int_advect s)
  have h_int_nu_lap : IntegrableOn (fun x => nu * vecDot (ω s x) (conf_lap_vec s x)) (Cube3 L) :=
    (h_id.int_conf_lap s).const_mul nu
  rw [MeasureTheory.integral_add h_int_sub h_int_nu_lap,
      MeasureTheory.integral_sub (h_id.int_stretch s) (h_id.int_advect s),
      MeasureTheory.integral_const_mul,
      h_id.advection_skew_cube s] at h_diff
  have h_lap_subst :
      nu * (∫ x in Cube3 L, vecDot (ω s x) (conf_lap_vec s x)) =
      - localConformalDissipation L nu φ ω s := by
    linarith [h_id.conformal_laplacian_ibp s]
  rw [h_lap_subst] at h_diff
  convert h_diff using 1
  unfold cubeStretching
  ring

end NavierStokesCubeEnergyPDE

#print axioms NavierStokesCubeEnergyPDE.derive_cube_energy_balance_from_projected_pde
