import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import NavierStokesMathlib.Layer4_RicciEinsteinPlanck.EinsteinAndWeyl.EinsteinConformalBounce
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv


open Real
open NavierStokesEinsteinBounce

namespace NavierStokesLQCBounce

-- ============================================================================
-- 1. ПАРАМЕТРЫ ПЕТЛЕВОЙ КВАНТОВОЙ КОСМОЛОГИИ (LQC) И МИНИМАЛЬНЫЙ КВАНТ ПЛОЩАДИ Δ
-- ============================================================================

/-- Параметры петлевой квантовой космологии: фундаментальные константы ОТО/КМ
    и безразмерный параметр Барберо — Иммирци γ > 0 -/
structure LQCParameters where
  p : EinsteinPlanckConstants
  gamma : ℝ
  hgamma_pos : 0 < gamma

/-- Минимальное ненулевое собственное значение оператора площади в LQG:
    Δ = 4 √3 π γ ℓ_P² -/
noncomputable def lqcAreaGap (lqc : LQCParameters) : ℝ :=
  4 * Real.sqrt 3 * Real.pi * lqc.gamma * planckLengthSq lqc.p

/-- Критическая плотность отскока LQC, выводимая из кванта площади Δ:
    ρ_crit^{LQC} = 3 c⁴ / (8 π G γ² Δ) = √3 c⁷ / (32 π² γ³ ℏ G²) -/
noncomputable def lqcCriticalDensity (lqc : LQCParameters) : ℝ :=
  3 * lqc.p.c ^ 4 / (8 * Real.pi * lqc.p.G * lqc.gamma ^ 2 * lqcAreaGap lqc)

lemma lqcAreaGap_pos (lqc : LQCParameters) : 0 < lqcAreaGap lqc := by
  unfold lqcAreaGap
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgam := lqc.hgamma_pos
  have hl2 := planckLengthSq_pos lqc.p
  positivity

lemma lqcCriticalDensity_pos (lqc : LQCParameters) : 0 < lqcCriticalDensity lqc := by
  unfold lqcCriticalDensity
  have hc := lqc.p.hc_pos
  have hpi := Real.pi_pos
  have hG := lqc.p.hG_pos
  have hgam := lqc.hgamma_pos
  have hDelta := lqcAreaGap_pos lqc
  positivity

/-- ЛЕММА 1 (Явная формула критической плотности Аштекара — Павловского — Сингха):
    Подстановка Δ = 4 √3 π γ (ℏ G / c³) преобразует 3 c⁴ / (8 π G γ² Δ)
    в фундаментальное выражение √3 c⁷ / (32 π² γ³ ℏ G²) -/
theorem lqcCriticalDensity_eq_explicit (lqc : LQCParameters) :
    lqcCriticalDensity lqc =
      Real.sqrt 3 * lqc.p.c ^ 7 / (32 * Real.pi ^ 2 * lqc.gamma ^ 3 * lqc.p.hbar * lqc.p.G ^ 2) := by
  unfold lqcCriticalDensity lqcAreaGap planckLengthSq
  have hG : lqc.p.G ≠ 0 := ne_of_gt lqc.p.hG_pos
  have hc : lqc.p.c ≠ 0 := ne_of_gt lqc.p.hc_pos
  have hh : lqc.p.hbar ≠ 0 := ne_of_gt lqc.p.hhbar_pos
  have hgam : lqc.gamma ≠ 0 := ne_of_gt lqc.hgamma_pos
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsqrt3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [hsq3]

-- ============================================================================
-- 2. ПОЛИМЕРИЗАЦИЯ СВЯЗНОСТИ АШТЕКАРА И ВЫВОД ФАКТОРА ОТСКОКА (1 - ρ / ρ_crit)
-- ============================================================================

/-- Эффективная динамика LQC с голономной полимеризацией связности Аштекара
    c_ash ↦ sin(μ̄ c_ash) / μ̄ (где θ(t) = μ̄(t) c_ash(t) — фаза голономии):
    1) Гамильтонова связь LQC: sin²(θ(t)) / (γ² Δ) = (8π G / (3 c⁴)) · ρ(t)
    2) Уравнение Гамильтона {p, H_eff}: H(t) = ȧ(t)/a(t) = sin(θ(t)) cos(θ(t)) / (γ √Δ) -/
structure LQCHolonomyPolymerizedSystem
    (lqc : LQCParameters)
    (a a_dot rho theta : ℝ → ℝ) : Prop where
  ha_pos : ∀ t : ℝ, 0 < a t
  hrho_nonneg : ∀ t : ℝ, 0 ≤ rho t
  /-- Полимеризованная гамильтонова связь LQC -/
  lqc_hamiltonian_constraint : ∀ t : ℝ,
    (Real.sin (theta t)) ^ 2 / (lqc.gamma ^ 2 * lqcAreaGap lqc) =
      (einsteinCoupling lqc.p / 3) * rho t
  /-- Уравнение Гамильтона для скорости расширения a(t) (эффект Джозефсона на спиновой сети) -/
  lqc_hamilton_flow : ∀ t : ℝ,
    a_dot t / a t =
      (Real.sin (theta t) * Real.cos (theta t)) / (lqc.gamma * Real.sqrt (lqcAreaGap lqc))

/-- ЛЕММА 2 (Автоматическая ограниченность плотности ρ(t) ≤ ρ_crit^{LQC}):
    Из sin²(θ(t)) ≤ 1 и гамильтоновой связи LQC автоматически следует
    верхний предел плотности энергии без дополнительных гипотез -/
theorem lqc_holonomy_implies_density_bound
    (lqc : LQCParameters) (a a_dot rho theta : ℝ → ℝ)
    (h_lqc : LQCHolonomyPolymerizedSystem lqc a a_dot rho theta)
    (t : ℝ) :
    rho t ≤ lqcCriticalDensity lqc := by
  have h_ham := h_lqc.lqc_hamiltonian_constraint t
  have h_sin_le : (Real.sin (theta t)) ^ 2 ≤ 1 := Real.sin_sq_le_one (theta t)
  have h_gam2_Delta_pos : 0 < lqc.gamma ^ 2 * lqcAreaGap lqc := by
    have hgam := lqc.hgamma_pos
    have hDelta := lqcAreaGap_pos lqc
    positivity
  have h_kap_pos : 0 < einsteinCoupling lqc.p := einsteinCoupling_pos lqc.p
  have h_kap_ne : einsteinCoupling lqc.p ≠ 0 := ne_of_gt h_kap_pos
  have h_lhs_le : (Real.sin (theta t)) ^ 2 / (lqc.gamma ^ 2 * lqcAreaGap lqc) ≤
      1 / (lqc.gamma ^ 2 * lqcAreaGap lqc) :=
    div_le_div_of_nonneg_right h_sin_le (le_of_lt h_gam2_Delta_pos)
  have h_rho_eq : rho t =
      (3 / einsteinCoupling lqc.p) * ((Real.sin (theta t)) ^ 2 / (lqc.gamma ^ 2 * lqcAreaGap lqc)) := by
    rw [h_ham]
    field_simp
  have h_crit_eq : lqcCriticalDensity lqc =
      (3 / einsteinCoupling lqc.p) * (1 / (lqc.gamma ^ 2 * lqcAreaGap lqc)) := by
    unfold lqcCriticalDensity einsteinCoupling
    have hc : lqc.p.c ≠ 0 := ne_of_gt lqc.p.hc_pos
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hG : lqc.p.G ≠ 0 := ne_of_gt lqc.p.hG_pos
    have hgam : lqc.gamma ≠ 0 := ne_of_gt lqc.hgamma_pos
    have hDelta : lqcAreaGap lqc ≠ 0 := ne_of_gt (lqcAreaGap_pos lqc)
    field_simp
  rw [h_rho_eq, h_crit_eq]
  exact mul_le_mul_of_nonneg_left h_lhs_le (by positivity)

/-- ТЕОРЕМА 1 (Главный вывод модифицированного уравнения Фридмана из голономий LQC):
    Из полимеризованной гамильтоновой связи и уравнения Гамильтона при помощи
    тригонометрического тождества sin²θ + cos²θ = 1 строго выводится
    00-компонента уравнений Эйнштейна (k = 0) с фактором отскока:
    G₀₀(t) = 3 (ȧ(t) / a(t))² = (8π G / c⁴) · ρ(t) · (1 - ρ(t) / ρ_crit^{LQC}) -/
theorem derive_lqc_friedmann_bounce_from_holonomy
    (lqc : LQCParameters) (a a_dot rho theta : ℝ → ℝ)
    (h_lqc : LQCHolonomyPolymerizedSystem lqc a a_dot rho theta)
    (t : ℝ) :
    einsteinTensor00 (a t) (a_dot t) 0 =
      einsteinCoupling lqc.p * (rho t * (1 - rho t / lqcCriticalDensity lqc)) := by
  have h_ham := h_lqc.lqc_hamiltonian_constraint t
  have h_flow := h_lqc.lqc_hamilton_flow t
  have h_trig : (Real.cos (theta t)) ^ 2 = 1 - (Real.sin (theta t)) ^ 2 :=
    Real.cos_sq' (theta t)
  have hDelta_pos : 0 < lqcAreaGap lqc := lqcAreaGap_pos lqc
  have hDelta_ne : lqcAreaGap lqc ≠ 0 := ne_of_gt hDelta_pos
  have hsqDelta : Real.sqrt (lqcAreaGap lqc) ^ 2 = lqcAreaGap lqc :=
    Real.sq_sqrt (le_of_lt hDelta_pos)
  have hgam_ne : lqc.gamma ≠ 0 := ne_of_gt lqc.hgamma_pos
  have hkap_ne : einsteinCoupling lqc.p ≠ 0 := ne_of_gt (einsteinCoupling_pos lqc.p)
  -- Выражаем sin²(θ) и ρ / ρ_crit^{LQC}
  have h_sin_sq : (Real.sin (theta t)) ^ 2 =
      (einsteinCoupling lqc.p / 3) * rho t * (lqc.gamma ^ 2 * lqcAreaGap lqc) := by
    rw [← h_ham]
    field_simp
  have h_ratio : rho t / lqcCriticalDensity lqc = (Real.sin (theta t)) ^ 2 := by
    rw [h_sin_sq]
    unfold lqcCriticalDensity einsteinCoupling
    have hc : lqc.p.c ≠ 0 := ne_of_gt lqc.p.hc_pos
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hG : lqc.p.G ≠ 0 := ne_of_gt lqc.p.hG_pos
    field_simp
  -- Вычисляем G₀₀ = 3 (ȧ/a)²
  unfold einsteinTensor00
  rw [h_flow, h_ratio]
  have h_lhs : 3 * ((Real.sin (theta t) * Real.cos (theta t)) /
      (lqc.gamma * Real.sqrt (lqcAreaGap lqc))) ^ 2 + 3 * 0 / (a t) ^ 2 =
      3 * ((Real.sin (theta t)) ^ 2 / (lqc.gamma ^ 2 * lqcAreaGap lqc)) * (Real.cos (theta t)) ^ 2 := by
    have h_denom : (lqc.gamma * Real.sqrt (lqcAreaGap lqc)) ^ 2 =
        lqc.gamma ^ 2 * lqcAreaGap lqc := by
      calc (lqc.gamma * Real.sqrt (lqcAreaGap lqc)) ^ 2
        _ = lqc.gamma ^ 2 * (Real.sqrt (lqcAreaGap lqc)) ^ 2 := by ring
        _ = lqc.gamma ^ 2 * lqcAreaGap lqc := by rw [hsqDelta]
    calc 3 * ((Real.sin (theta t) * Real.cos (theta t)) /
            (lqc.gamma * Real.sqrt (lqcAreaGap lqc))) ^ 2 + 3 * 0 / (a t) ^ 2
      _ = 3 * ((Real.sin (theta t)) ^ 2 * (Real.cos (theta t)) ^ 2) /
            (lqc.gamma * Real.sqrt (lqcAreaGap lqc)) ^ 2 := by ring
      _ = 3 * ((Real.sin (theta t)) ^ 2 * (Real.cos (theta t)) ^ 2) /
            (lqc.gamma ^ 2 * lqcAreaGap lqc) := by rw [h_denom]
      _ = 3 * ((Real.sin (theta t)) ^ 2 / (lqc.gamma ^ 2 * lqcAreaGap lqc)) *
            (Real.cos (theta t)) ^ 2 := by ring
  rw [h_lhs, h_ham, h_trig]
  ring

-- ============================================================================
-- 3. ПРЯМОЙ МОСТ В `ConformalEinsteinBounceSystem` И АНТИВАКУУМНЫЙ СВИДЕТЕЛЬ
-- ============================================================================

/-- ТЕОРЕМА 2 (Вертикальная интеграция с модулем ОТО):
    Любая голономно-полимеризованная система LQC автоматически порождает
    верифицированную систему `ConformalEinsteinBounceSystem` с критической
    плотностью ρ_crit^{LQC} (наследуя отскок ȧ(t₀) = 0 и ограниченность Хаббла) -/
theorem toConformalEinsteinBounceSystem
    (lqc : LQCParameters) (a a_dot rho theta : ℝ → ℝ)
    (h_lqc : LQCHolonomyPolymerizedSystem lqc a a_dot rho theta) :
    ConformalEinsteinBounceSystem lqc.p 0 (lqcCriticalDensity lqc) a a_dot rho where
  hk_nonneg := le_rfl
  hrho_crit_pos := lqcCriticalDensity_pos lqc
  ha_pos := h_lqc.ha_pos
  hrho_nonneg := h_lqc.hrho_nonneg
  hrho_bounded := lqc_holonomy_implies_density_bound lqc a a_dot rho theta h_lqc
  einstein_00_equation := derive_lqc_friedmann_bounce_from_holonomy lqc a a_dot rho theta h_lqc

/-- ЯВНЫЙ СВИДЕТЕЛЬ ВЫВОДА ОТСКОКА ИЗ ГОЛОНОМИЙ LQC (ANTI-VACUITY WITNESS):
    В точке квантового отскока θ(0) = π/2 (sin θ = 1, cos θ = 0) система LQC
    с G = 1, c = 1, ℏ = 1, γ = 1 достигает критической плотности ρ(0) = ρ_crit^{LQC}
    и реализует точный упругий отскок ȧ(0) = 0 без sorry -/
theorem witness_lqc_holonomy_bounce :
    ∃ (lqc : LQCParameters) (a a_dot rho theta : ℝ → ℝ),
      a 0 = planckLength lqc.p ∧
      a_dot 0 = 0 ∧
      rho 0 = lqcCriticalDensity lqc ∧
      LQCHolonomyPolymerizedSystem lqc a a_dot rho theta := by
  let p : EinsteinPlanckConstants := {
    G := 1
    c := 1
    hbar := 1
    hG_pos := zero_lt_one
    hc_pos := zero_lt_one
    hhbar_pos := zero_lt_one
  }
  let lqc : LQCParameters := {
    p := p
    gamma := 1
    hgamma_pos := zero_lt_one
  }
  let a_eq : ℝ → ℝ := fun _ ↦ 1
  let adot_eq : ℝ → ℝ := fun _ ↦ 0
  let rho_eq : ℝ → ℝ := fun _ ↦ lqcCriticalDensity lqc
  let theta_eq : ℝ → ℝ := fun _ ↦ Real.pi / 2
  have h_sys : LQCHolonomyPolymerizedSystem lqc a_eq adot_eq rho_eq theta_eq := {
    ha_pos := fun _ ↦ zero_lt_one
    hrho_nonneg := fun _ ↦ le_of_lt (lqcCriticalDensity_pos lqc)
    lqc_hamiltonian_constraint := fun _ ↦ by
      dsimp [theta_eq, rho_eq]
      rw [Real.sin_pi_div_two]
      unfold lqcCriticalDensity einsteinCoupling
      have hc : lqc.p.c ≠ 0 := ne_of_gt lqc.p.hc_pos
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hG : lqc.p.G ≠ 0 := ne_of_gt lqc.p.hG_pos
      have hgam : lqc.gamma ≠ 0 := ne_of_gt lqc.hgamma_pos
      have hDelta : lqcAreaGap lqc ≠ 0 := ne_of_gt (lqcAreaGap_pos lqc)
      field_simp
    lqc_hamilton_flow := fun _ ↦ by
      dsimp [a_eq, adot_eq, theta_eq]
      rw [Real.cos_pi_div_two]
      ring
  }
  refine ⟨lqc, a_eq, adot_eq, rho_eq, theta_eq, ?_, rfl, rfl, h_sys⟩
  unfold planckLength planckLengthSq
  dsimp [lqc, p, a_eq]
  norm_num

/-- Конструктивный динамический свидетель отскока LQC с точной производной `HasDerivAt a (a_dot t) t`:
    `a(t) = exp(sin(t)^2 / (2 * √Δ))` достигает глобального планковского минимума `a(0) = 1`,
    сжимается при `t ∈ (-1, 0)` (`a_dot t < 0`), отскакивает при `t = 0` (`a_dot 0 = 0`)
    и расширяется при `t ∈ (0, 1)` (`0 < a_dot t`). -/
theorem witness_dynamic_lqc_bounce :
    ∃ (lqc : LQCParameters) (a a_dot rho theta : ℝ → ℝ),
      (∀ t : ℝ, HasDerivAt a (a_dot t) t) ∧
      (∀ t : ℝ, 1 ≤ a t) ∧
      a 0 = 1 ∧
      (∀ t ∈ Set.Ioo (-1 : ℝ) 0, a_dot t < 0) ∧
      a_dot 0 = 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < a_dot t) ∧
      LQCHolonomyPolymerizedSystem lqc a a_dot rho theta := by
  let p : EinsteinPlanckConstants := {
    G := 1
    c := 1
    hbar := 1
    hG_pos := zero_lt_one
    hc_pos := zero_lt_one
    hhbar_pos := zero_lt_one
  }
  let lqc : LQCParameters := {
    p := p
    gamma := 1
    hgamma_pos := zero_lt_one
  }
  let Δ := lqcAreaGap lqc
  have hΔ_pos : 0 < Δ := lqcAreaGap_pos lqc
  have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have hsqrt_ne : Real.sqrt Δ ≠ 0 := ne_of_gt hsqrt_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  let theta : ℝ → ℝ := fun t => Real.pi / 2 - t
  let rho : ℝ → ℝ := fun t => lqcCriticalDensity lqc * (Real.sin (theta t)) ^ 2
  let a : ℝ → ℝ := fun t => Real.exp ((Real.sin t) ^ 2 / (2 * Real.sqrt Δ))
  let a_dot : ℝ → ℝ := fun t =>
    a t * ((1 / (1 * Real.sqrt Δ)) * Real.sin (theta t) * Real.cos (theta t))
  refine ⟨lqc, a, a_dot, rho, theta, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Точное дифференциальное тождество d(a)/dt = a_dot(t) для всех t ∈ ℝ
    intro t
    have h_sin : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    have h_sq : HasDerivAt (fun s => (Real.sin s) ^ 2) (2 * Real.sin t * Real.cos t) t := by
      have h_mul : HasDerivAt (fun s => Real.sin s * Real.sin s)
          (Real.cos t * Real.sin t + Real.sin t * Real.cos t) t := h_sin.mul h_sin
      have h_fn : (fun s => Real.sin s * Real.sin s) = (fun s => (Real.sin s) ^ 2) := by
        ext s; ring
      have h_val : Real.cos t * Real.sin t + Real.sin t * Real.cos t = 2 * Real.sin t * Real.cos t := by
        ring
      rwa [h_fn, h_val] at h_mul

    have h_arg : HasDerivAt (fun s => (Real.sin s) ^ 2 / (2 * Real.sqrt Δ))
        ((2 * Real.sin t * Real.cos t) / (2 * Real.sqrt Δ)) t :=
      h_sq.div_const (2 * Real.sqrt Δ)
    have h_exp : HasDerivAt a
        (a t * ((2 * Real.sin t * Real.cos t) / (2 * Real.sqrt Δ))) t :=
      (Real.hasDerivAt_exp _).comp t h_arg
    have h_eq : a t * ((2 * Real.sin t * Real.cos t) / (2 * Real.sqrt Δ)) = a_dot t := by
      dsimp [a_dot, theta]
      rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      field_simp [hsqrt_ne]
    rwa [h_eq] at h_exp
  · -- 2. Глобальный планковский минимум a(t) ≥ 1
    intro t
    dsimp [a]
    rw [Real.one_le_exp_iff]
    positivity
  · -- 3. В точке отскока a(0) = 1
    dsimp [a]
    simp
  · -- 4. Фаза сжатия: при t ∈ (-1, 0) имеем a_dot(t) < 0
    intro t ht
    dsimp [a_dot, theta]
    rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    have ha : 0 < a t := Real.exp_pos _
    have hcos : 0 < Real.cos t := by
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith [ht.1, ht.2, Real.two_le_pi]
    have hsin : Real.sin t < 0 := by
      apply Real.sin_neg_of_neg_of_neg_pi_lt ht.2
      linarith [ht.1, Real.two_le_pi]
    have h1 : 0 < 1 / (1 * Real.sqrt Δ) := by positivity
    have h2 : Real.cos t * Real.sin t < 0 := mul_neg_of_pos_of_neg hcos hsin
    have h3 : (1 / (1 * Real.sqrt Δ)) * Real.cos t * Real.sin t < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg ha h3
  · -- 5. Точка отскока: a_dot(0) = 0
    dsimp [a_dot, theta]
    simp [Real.cos_pi_div_two]
  · -- 6. Фаза расширения: при t ∈ (0, 1) имеем 0 < a_dot(t)
    intro t ht
    dsimp [a_dot, theta]
    rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    have ha : 0 < a t := Real.exp_pos _
    have hcos : 0 < Real.cos t := by
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith [ht.1, ht.2, Real.two_le_pi]
    have hsin : 0 < Real.sin t := by
      apply Real.sin_pos_of_pos_of_lt_pi ht.1
      linarith [ht.2, Real.two_le_pi]
    positivity
  · -- 7. Проверка всех 4 полей LQCHolonomyPolymerizedSystem
    refine {
      ha_pos := fun _ => Real.exp_pos _
      hrho_nonneg := fun t => mul_nonneg (le_of_lt (lqcCriticalDensity_pos lqc)) (sq_nonneg _)
      lqc_hamiltonian_constraint := fun t => ?_
      lqc_hamilton_flow := fun t => ?_
    }
    · dsimp [rho, lqcCriticalDensity, einsteinCoupling, Δ, lqc, p]
      field_simp [hΔ_ne, hpi_ne]
    · dsimp [a_dot, Δ, lqc, p]
      have ha_ne : a t ≠ 0 := ne_of_gt (Real.exp_pos _)
      field_simp [ha_ne, hsqrt_ne]


end NavierStokesLQCBounce

#print axioms NavierStokesLQCBounce.lqcCriticalDensity_eq_explicit
#print axioms NavierStokesLQCBounce.derive_lqc_friedmann_bounce_from_holonomy
#print axioms NavierStokesLQCBounce.toConformalEinsteinBounceSystem
#print axioms NavierStokesLQCBounce.witness_lqc_holonomy_bounce
#eval IO.println "⚛️ МОДУЛЬ LQC (ВЫВОД ОТСКОКА ИЗ ГОЛОНОМИЙ АШТЕКАРА И КВАНТА ПЛОЩАДИ Δ) ВЕРИФИЦИРОВАН БЕЗ SORRY!"
#print axioms NavierStokesLQCBounce.witness_dynamic_lqc_bounce
