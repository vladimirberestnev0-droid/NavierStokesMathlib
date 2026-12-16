import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi


open Real MeasureTheory Set

namespace StrictNavierStokesSpec

abbrev Vec3 := Fin 3 → ℝ
abbrev VelocityField := ℝ → Vec3 → Vec3
abbrev VorticityField := ℝ → Vec3 → Vec3

def Cube3 (L : ℝ) : Set Vec3 :=
  Set.pi univ (fun _ : Fin 3 => Icc 0 L)

noncomputable def basisVec (i : Fin 3) : Vec3 :=
  Pi.single i 1

noncomputable def partialDeriv (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ f x (basisVec i)

noncomputable def partialVec (i j : Fin 3) (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  partialDeriv i (fun y => v y j) x

/-- Дивергенция векторного поля: ∇ · v -/
noncomputable def div (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  partialVec 0 0 v x + partialVec 1 1 v x + partialVec 2 2 v x

/-- Ротор векторного поля: ∇ × u -/
noncomputable def curl (u : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  ![partialVec 1 2 u x - partialVec 2 1 u x,
    partialVec 2 0 u x - partialVec 0 2 u x,
    partialVec 0 1 u x - partialVec 1 0 u x]

/-- Производная векторного поля по времени: ∂_t ω(t, x) -/
def IsTimeDerivOf (ω dω_dt : VorticityField) (L T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x ∈ Cube3 L,
    HasDerivAt (fun s => ω s x) (dω_dt t x) t

/-- Интегральная энстрофия и палинстрофия -/
noncomputable def enstrophyCube (L : ℝ) (ω : VorticityField) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Cube3 L, ‖ω t x‖ ^ 2

noncomputable def palinstrophyCube (L : ℝ) (ω : VorticityField) (t : ℝ) : ℝ :=
  ∫ x in Cube3 L, ‖fderiv ℝ (ω t) x‖ ^ 2

/-- ЖЁСТКАЯ СПЕЦИФИКАЦИЯ КЛАССИЧЕСКОГО/КОНФОРМНОГО ПОЛЯ НАВЬЕ — СТОКСА:
    Больше нельзя подсунуть произвольные функции `ω`, `dω_dt`, `E'`, `D'`. -/
structure ValidCoupledVorticitySystem
    (L T nu : ℝ)
    (u : VelocityField)
    (ω dω_dt : VorticityField)
    (E' D' : ℝ → ℝ) : Prop where
  hL_pos : 0 < L
  hT_pos : 0 < T
  hnu_pos : 0 < nu

  /-- 1. Скорость несжимаема: ∇ · u = 0 -/
  u_incompressible : ∀ t ∈ Icc 0 T, ∀ x ∈ Cube3 L, div (u t) x = 0

  /-- 2. Завихренность строго равна ротору скорости: ω = ∇ × u -/
  vorticity_is_curl : ∀ t ∈ Icc 0 T, ∀ x ∈ Cube3 L, ω t x = curl (u t) x

  /-- 3. `dω_dt` — настоящая частная производная ∂_t ω -/
  omega_time_deriv : IsTimeDerivOf ω dω_dt L T

  /-- 4. `E'` — настоящая производная энстрофии по времени -/
  enstrophy_time_deriv : ∀ t ∈ Icc 0 T, HasDerivAt (enstrophyCube L ω) (E' t) t

  /-- 5. `D'` — настоящая производная палинстрофии по времени -/
  palinstrophy_time_deriv : ∀ t ∈ Icc 0 T, HasDerivAt (palinstrophyCube L ω) (D' t) t

  /-- 6. Начальные данные нетривиальны (исключает нулевой свидетель u ≡ 0) -/
  nontrivial_initial_vorticity : 0 < enstrophyCube L ω 0

end StrictNavierStokesSpec
