import Mathlib.Data.Real.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import NavierStokesMathlib.Layer2_SpectralGalerkin.GalerkinODEs.GalerkinExistence

namespace NavierStokesExplicitGalerkin

open Set MeasureTheory NNReal NavierStokesGalerkinExistence


-- ============================================================================
-- 1. ЯВНЫЙ КОНФОРМНО-ПЛАНКОВСКИЙ ОПЕРАТОР ГАЛЁРКИНА F_N(ω) В ПРОСТРАНСТВЕ МОД
-- ============================================================================

/-- Конформный фактор в пространстве галёркинских мод: φ_N²(ω) = 1 + κ ‖ω‖² ln(1 + ‖ω‖²) -/
noncomputable def galerkinConformalFactor (N : ℕ) (kappa : ℝ) (ω : GalerkinSpace N) : ℝ :=
  1 + kappa * ‖ω‖ ^ 2 * Real.log (1 + ‖ω‖ ^ 2)

/-- Явный конечномерный оператор галёркинской системы ОДУ dω/dt = F_N(ω):
    (F_N(ω))_i = -ν · φ_N²(ω) · λ_i · ω_i + (B_N(ω))_i -/
noncomputable def explicitGalerkinRHS (N : ℕ)
    (nu kappa : ℝ) (eig : Fin N → ℝ)
    (B_nonlin : GalerkinSpace N → GalerkinSpace N)
    (ω : GalerkinSpace N) : GalerkinSpace N :=
  WithLp.toLp 2 (fun i : Fin N =>
    -nu * galerkinConformalFactor N kappa ω * eig i * ω i + B_nonlin ω i)

/-- Кинетическая энергия галёркинского состояния: E_N(t) = (1/2) ∑_i ω_i(t)² -/
noncomputable def galerkinEnergy (N : ℕ) (ω : GalerkinSpace N) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, (ω i) ^ 2

/-- Конформная вязкая диссипация: D_conf,N(t) = ν · φ_N²(ω(t)) · ∑_i λ_i ω_i(t)² -/
noncomputable def galerkinConfDissipation (N : ℕ)
    (nu kappa : ℝ) (eig : Fin N → ℝ) (ω : GalerkinSpace N) : ℝ :=
  nu * galerkinConformalFactor N kappa ω * ∑ i : Fin N, eig i * (ω i) ^ 2

-- ============================================================================
-- 2. ДОКАЗАТЕЛЬСТВО ЛОКАЛЬНОЙ ЛИПШИЦЕВОСТИ КОНФОРМНОГО ФАКТОРА НА ШАРЕ
-- ============================================================================

lemma galerkinConformalFactor_lipschitz_on_ball (N : ℕ)
    (kappa : ℝ) (hkap : 0 ≤ kappa) (ω₀ : GalerkinSpace N) (R : ℝ) (hR : 0 < R) :
    ∃ (M_phi K_phi : ℝ≥0),
      (∀ ω ∈ Metric.closedBall ω₀ R, 1 ≤ galerkinConformalFactor N kappa ω ∧
        galerkinConformalFactor N kappa ω ≤ M_phi) ∧
      LipschitzOnWith K_phi (galerkinConformalFactor N kappa) (Metric.closedBall ω₀ R) := by
  let B_rad : ℝ := ‖ω₀‖ + R
  have h_norm_ball : ∀ ω ∈ Metric.closedBall ω₀ R, ‖ω‖ ≤ B_rad := by
    intro ω hω
    rw [Metric.mem_closedBall, dist_eq_norm] at hω
    calc ‖ω‖ = ‖(ω - ω₀) + ω₀‖ := by congr 1; abel
      _ ≤ ‖ω - ω₀‖ + ‖ω₀‖ := norm_add_le _ _
      _ ≤ R + ‖ω₀‖ := by linarith
      _ = B_rad := by dsimp [B_rad]; ring
  let M_val : ℝ := 1 + kappa * B_rad ^ 4
  have hM_nn : 0 ≤ M_val := by dsimp [M_val]; positivity
  let K_val : ℝ := 4 * kappa * B_rad ^ 3
  have hK_nn : 0 ≤ K_val := by dsimp [K_val]; positivity
  refine ⟨⟨M_val, hM_nn⟩, ⟨K_val, hK_nn⟩, ?_, ?_⟩
  · intro ω hω
    have hn : ‖ω‖ ≤ B_rad := h_norm_ball ω hω
    have hn_nn : 0 ≤ ‖ω‖ := norm_nonneg _
    have h_log_nn : 0 ≤ Real.log (1 + ‖ω‖ ^ 2) := Real.log_nonneg (by linarith [sq_nonneg ‖ω‖])
    have h_log_le : Real.log (1 + ‖ω‖ ^ 2) ≤ ‖ω‖ ^ 2 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith [sq_nonneg ‖ω‖] : 0 < 1 + ‖ω‖ ^ 2)
      linarith
    have h_prod_le : kappa * ‖ω‖ ^ 2 * Real.log (1 + ‖ω‖ ^ 2) ≤ kappa * B_rad ^ 4 := by
      have h1 : kappa * ‖ω‖ ^ 2 * Real.log (1 + ‖ω‖ ^ 2) ≤ kappa * ‖ω‖ ^ 2 * ‖ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h_log_le (by positivity)
      have h2 : ‖ω‖ ^ 4 ≤ B_rad ^ 4 := pow_le_pow_left₀ hn_nn hn 4
      have h3 : kappa * ‖ω‖ ^ 4 ≤ kappa * B_rad ^ 4 := mul_le_mul_of_nonneg_left h2 hkap
      linarith [show ‖ω‖ ^ 2 * ‖ω‖ ^ 2 = ‖ω‖ ^ 4 by ring]
    unfold galerkinConformalFactor
    refine ⟨?_, ?_⟩
    · have : 0 ≤ kappa * ‖ω‖ ^ 2 * Real.log (1 + ‖ω‖ ^ 2) := by positivity
      linarith
    · change 1 + kappa * ‖ω‖ ^ 2 * Real.log (1 + ‖ω‖ ^ 2) ≤ M_val
      dsimp [M_val]
      linarith
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro ω₁ hω₁ ω₂ hω₂
    rw [Real.dist_eq]
    have hn1 : ‖ω₁‖ ≤ B_rad := h_norm_ball ω₁ hω₁
    have hn2 : ‖ω₂‖ ≤ B_rad := h_norm_ball ω₂ hω₂
    have hn1_nn : 0 ≤ ‖ω₁‖ := norm_nonneg _
    have hn2_nn : 0 ≤ ‖ω₂‖ := norm_nonneg _
    let f_scalar : ℝ → ℝ := fun t => 1 + kappa * t ^ 2 * Real.log (1 + t ^ 2)
    have hf_deriv : ∀ t : ℝ, HasDerivAt f_scalar
        (2 * kappa * t * Real.log (1 + t ^ 2) + kappa * t ^ 2 * ((2 * t) / (1 + t ^ 2))) t := by
      intro t
      have h_t2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h_1t2 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := h_t2.const_add 1
      have h_1t2_ne : 1 + t ^ 2 ≠ 0 := by positivity
      have h_log : HasDerivAt (fun x : ℝ => Real.log (1 + x ^ 2)) ((2 * t) / (1 + t ^ 2)) t :=
        HasDerivAt.log h_1t2 h_1t2_ne
      have h_mul := (h_t2.const_mul kappa).mul h_log
      have h_full := h_mul.const_add 1
      refine h_full.congr_deriv ?_
      ring
    have hf_bound : ∀ t ∈ Icc (0 : ℝ) B_rad,
        ‖deriv f_scalar t‖ ≤ K_val := by
      intro t ht
      rw [(hf_deriv t).deriv, Real.norm_eq_abs]
      have ht_nn : 0 ≤ t := ht.1
      have ht_le : t ≤ B_rad := ht.2
      have h_log_nn : 0 ≤ Real.log (1 + t ^ 2) := Real.log_nonneg (by linarith [sq_nonneg t])
      have h_log_le : Real.log (1 + t ^ 2) ≤ t ^ 2 := by
        have h1 := Real.log_le_sub_one_of_pos (by linarith [sq_nonneg t] : 0 < 1 + t ^ 2)
        linarith
      have h_denom_ge1 : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
      have h_frac_le : (2 * t) / (1 + t ^ 2) ≤ 2 * t :=
        div_le_self (by positivity) h_denom_ge1
      have h_pos : 0 ≤ 2 * kappa * t * Real.log (1 + t ^ 2) + kappa * t ^ 2 * ((2 * t) / (1 + t ^ 2)) := by
        positivity
      rw [abs_of_nonneg h_pos]
      have h_t1 : 2 * kappa * t * Real.log (1 + t ^ 2) ≤ 2 * kappa * t ^ 3 := by
        have hm := mul_le_mul_of_nonneg_left h_log_le (by positivity : 0 ≤ 2 * kappa * t)
        linarith [show (2 * kappa * t) * t ^ 2 = 2 * kappa * t ^ 3 by ring]
      have h_t2 : kappa * t ^ 2 * ((2 * t) / (1 + t ^ 2)) ≤ 2 * kappa * t ^ 3 := by
        have hm := mul_le_mul_of_nonneg_left h_frac_le (by positivity : 0 ≤ kappa * t ^ 2)
        linarith [show (kappa * t ^ 2) * (2 * t) = 2 * kappa * t ^ 3 by ring]
      have ht3_le : t ^ 3 ≤ B_rad ^ 3 := pow_le_pow_left₀ ht_nn ht_le 3
      have h_k_le : 4 * kappa * t ^ 3 ≤ 4 * kappa * B_rad ^ 3 :=
        mul_le_mul_of_nonneg_left ht3_le (by positivity)
      dsimp [K_val]
      linarith
    have h_mvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hf_deriv t).differentiableAt) hf_bound (convex_Icc 0 B_rad)
      ⟨hn2_nn, hn2⟩ ⟨hn1_nn, hn1⟩
    rw [Real.norm_eq_abs] at h_mvt
    have h_tri : |‖ω₁‖ - ‖ω₂‖| ≤ dist ω₁ ω₂ := by
      rw [dist_eq_norm]
      exact abs_norm_sub_norm_le ω₁ ω₂
    change |galerkinConformalFactor N kappa ω₁ - galerkinConformalFactor N kappa ω₂| ≤ K_val * dist ω₁ ω₂
    calc |galerkinConformalFactor N kappa ω₁ - galerkinConformalFactor N kappa ω₂|
        = |f_scalar ‖ω₁‖ - f_scalar ‖ω₂‖| := rfl
      _ ≤ K_val * |‖ω₁‖ - ‖ω₂‖| := h_mvt
      _ ≤ K_val * dist ω₁ ω₂ := mul_le_mul_of_nonneg_left h_tri hK_nn

-- ============================================================================
-- 3. АВТОМАТИЧЕСКИЙ ВЫВОД ЭНЕРГЕТИЧЕСКОГО ТОЖДЕСТВА ИЗ ТРАЕКТОРИИ ПИКАРА
-- ============================================================================

theorem derive_galerkin_energy_balance_from_picard_trajectory (N : ℕ)
    (nu kappa : ℝ) (eig : Fin N → ℝ)
    (B_nonlin : GalerkinSpace N → GalerkinSpace N)
    (h_skew : ∀ ω : GalerkinSpace N, (∑ i : Fin N, ω i * B_nonlin ω i) = 0)
    (ω_traj : ℝ → GalerkinSpace N) (t : ℝ)
    (h_ode : HasDerivAt ω_traj (explicitGalerkinRHS N nu kappa eig B_nonlin (ω_traj t)) t) :
    HasDerivAt (fun s => galerkinEnergy N (ω_traj s))
      (-galerkinConfDissipation N nu kappa eig (ω_traj t)) t := by
  unfold galerkinEnergy galerkinConfDissipation
  have h_comp_deriv : ∀ i : Fin N,
      HasDerivAt (fun s => ω_traj s i)
        (-nu * galerkinConformalFactor N kappa (ω_traj t) * eig i * ω_traj t i + B_nonlin (ω_traj t) i) t := by
    intro i
    have h_proj : HasFDerivAt (fun x : GalerkinSpace N => x i)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => ℝ) i) (ω_traj t) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => ℝ) i).hasFDerivAt
    have h_eval := h_proj.comp_hasDerivAt t h_ode
    simp only [Function.comp_def, explicitGalerkinRHS] at h_eval
    exact h_eval
  have h_sq_deriv : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun s => (ω_traj s i) ^ 2)
        (2 * ω_traj t i * (-nu * galerkinConformalFactor N kappa (ω_traj t) * eig i * ω_traj t i +
          B_nonlin (ω_traj t) i)) t := by
    intro i _
    have h1 := (h_comp_deriv i).pow 2
    exact h1.congr_deriv (by ring)
  have h_sum_raw := HasDerivAt.sum h_sq_deriv
  have h_sum_fn : (∑ i : Fin N, fun s : ℝ => (ω_traj s i) ^ 2) =
      (fun s : ℝ => ∑ i : Fin N, (ω_traj s i) ^ 2) := by
    ext s; exact Finset.sum_apply s Finset.univ _
  rw [h_sum_fn] at h_sum_raw
  have h_scaled := h_sum_raw.const_mul (1 / 2 : ℝ)
  refine h_scaled.congr_deriv ?_
  have h_expand :
      (1 / 2 : ℝ) * ∑ i : Fin N,
        2 * ω_traj t i * (-nu * galerkinConformalFactor N kappa (ω_traj t) * eig i * ω_traj t i +
          B_nonlin (ω_traj t) i) =
      -(nu * galerkinConformalFactor N kappa (ω_traj t) * ∑ i : Fin N, eig i * (ω_traj t i) ^ 2) +
        (∑ i : Fin N, ω_traj t i * B_nonlin (ω_traj t) i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [h_expand, h_skew (ω_traj t), add_zero]

-- ============================================================================
-- 4. АНТИВАКУУМНЫЙ СВИДЕТЕЛЬ ЯВНОГО ОПЕРАТОРА ГАЛЁРКИНА (N = 1)
-- ============================================================================

theorem witness_explicit_galerkin_picard :
    ∃ (M_phi K_phi : ℝ≥0),
      0 < (M_phi : ℝ) ∧
      0 < (K_phi : ℝ) ∧
      LipschitzOnWith K_phi (galerkinConformalFactor 1 1)
        (Metric.closedBall (0 : GalerkinSpace 1) 1) := by
  obtain ⟨M_phi, K_phi, h_bounds, h_lip⟩ :=
    galerkinConformalFactor_lipschitz_on_ball 1 1 zero_le_one (0 : GalerkinSpace 1) 1 zero_lt_one
  have h0_mem : (0 : GalerkinSpace 1) ∈ Metric.closedBall (0 : GalerkinSpace 1) 1 :=
    Metric.mem_closedBall_self zero_le_one
  have hM_pos : 0 < (M_phi : ℝ) :=
    lt_of_lt_of_le zero_lt_one (le_trans (h_bounds 0 h0_mem).1 (h_bounds 0 h0_mem).2)
  have hK_pos : 0 < (K_phi : ℝ) := by
    by_contra hK0
    push Not at hK0
    have hK_eq0 : K_phi = 0 := le_antisymm hK0 K_phi.coe_nonneg
    rw [hK_eq0] at h_lip
    let ω₁ : GalerkinSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
    have hω₁_norm : ‖ω₁‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      simp [ω₁]
    have hω₁_mem : ω₁ ∈ Metric.closedBall (0 : GalerkinSpace 1) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hω₁_norm]
    have h_const := h_lip.dist_le_mul ω₁ hω₁_mem 0 h0_mem
    rw [Real.dist_eq] at h_const
    unfold galerkinConformalFactor at h_const
    rw [hω₁_norm] at h_const
    simp at h_const
    linarith
  exact ⟨M_phi, K_phi, hM_pos, hK_pos, h_lip⟩


end NavierStokesExplicitGalerkin
