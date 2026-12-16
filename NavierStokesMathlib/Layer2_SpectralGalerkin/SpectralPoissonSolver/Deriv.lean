import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import NavierStokesMathlib.Layer2_SpectralGalerkin.LerayAndPoisson.SpectralPoissonSolver.Bounds

open Real Finset Filter Topology

namespace NavierStokesSpectralPoissonWitness

set_option maxHeartbeats 1600000

-- ============================================================================
-- 1. РАЗЛОЖЕНИЕ РАЗНОСТИ БЕСКОНЕЧНЫХ СУММ
-- ============================================================================

lemma abs_tsum_sub_tsum_le
    (a b u : Mode3 → ℝ) (hu : Summable u)
    (ha : ∀ k, |a k| ≤ u k) (hb : ∀ k, |b k| ≤ u k)
    (S : Finset Mode3) :
    |(∑' k, a k) - (∑' k, b k)| ≤
      (∑ k ∈ S, |a k - b k|) + 2 * (∑' k : {k : Mode3 // k ∉ S}, u k.1) := by
  have h_sum_a : Summable a := Summable.of_norm_bounded hu (fun k => ha k)
  have h_sum_b : Summable b := Summable.of_norm_bounded hu (fun k => hb k)
  have h_sub : (∑' k, a k) - (∑' k, b k) = ∑' k, (a k - b k) := (h_sum_a.tsum_sub h_sum_b).symm
  rw [h_sub]
  have h_split := ((h_sum_a.sub h_sum_b).sum_add_tsum_compl (s := S)).symm
  rw [h_split]
  have h_tri1 := abs_add_le (∑ k ∈ S, (a k - b k)) (∑' k : {k : Mode3 // k ∉ S}, (a k.1 - b k.1))
  have h_fin_le : |∑ k ∈ S, (a k - b k)| ≤ ∑ k ∈ S, |a k - b k| :=
    Finset.abs_sum_le_sum_abs _ S
  have h_tail_summable : Summable (fun k : {k : Mode3 // k ∉ S} => 2 * u k.1) :=
    (hu.subtype _).mul_left 2
  have h_norm_sum : Summable (fun k : {k : Mode3 // k ∉ S} => ‖a k.1 - b k.1‖) :=
    (h_sum_a.sub h_sum_b).norm.subtype _
  have h_tail_le : |∑' k : {k : Mode3 // k ∉ S}, (a k.1 - b k.1)| ≤
      ∑' k : {k : Mode3 // k ∉ S}, 2 * u k.1 := by
    refine (norm_tsum_le_tsum_norm h_norm_sum).trans ?_
    refine h_norm_sum.tsum_le_tsum (fun k => ?_) h_tail_summable
    rw [Real.norm_eq_abs]
    have h1 := abs_sub (a k.1) (b k.1)
    have h2 := ha k.1
    have h3 := hb k.1
    linarith
  have h_final : |∑ k ∈ S, (a k - b k) + ∑' k : {k : Mode3 // k ∉ S}, (a k.1 - b k.1)|
      ≤ ∑ k ∈ S, |a k - b k| + 2 * ∑' k : {k : Mode3 // k ∉ S}, u k.1 := by
    calc |∑ k ∈ S, (a k - b k) + ∑' k : {k : Mode3 // k ∉ S}, (a k.1 - b k.1)|
        ≤ |∑ k ∈ S, (a k - b k)| + |∑' k : {k : Mode3 // k ∉ S}, (a k.1 - b k.1)| := h_tri1
      _ ≤ (∑ k ∈ S, |a k - b k|) + (∑' k : {k : Mode3 // k ∉ S}, 2 * u k.1) := by
          linarith [h_fin_le, h_tail_le]
      _ = ∑ k ∈ S, |a k - b k| + 2 * ∑' k : {k : Mode3 // k ∉ S}, u k.1 := by
          rw [tsum_mul_left]
  exact h_final

-- ============================================================================
-- 2. ПОЧЛЕННОЕ ДИФФЕРЕНЦИРОВАНИЕ ВЕЩЕСТВЕННОГО РЯДА
-- ============================================================================

set_option maxHeartbeats 800000 in
theorem hasDerivAt_tsum_real
    (f f' : Mode3 → ℝ → ℝ) (u : Mode3 → ℝ) (t₀ : ℝ)
    (hu : Summable u)
    (hf_deriv : ∀ k t, HasDerivAt (f k) (f' k t) t)
    (hf'_bound : ∀ k t, |f' k t| ≤ u k)
    (hf_sum : ∀ t, Summable (fun k => f k t)) :
    HasDerivAt (fun t => ∑' k, f k t) (∑' k, f' k t₀) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  have hu_nonneg : ∀ k : Mode3, 0 ≤ u k := fun k => le_trans (abs_nonneg _) (hf'_bound k t₀)
  have h_tail_tendsto : Tendsto (fun S : Finset Mode3 => ∑' k : {k : Mode3 // k ∉ S}, u k.1)
      atTop (nhds 0) := by
    have h_eq : (fun S : Finset Mode3 => ∑' k : {k : Mode3 // k ∉ S}, u k.1) =
        fun S : Finset Mode3 => (∑' k, u k) - ∑ k ∈ S, u k := by
      ext S
      have h_s := hu.sum_add_tsum_subtype_compl S
      linarith
    rw [h_eq]
    have h_sum : Tendsto (fun S : Finset Mode3 => ∑ k ∈ S, u k) atTop (nhds (∑' k, u k)) :=
      hu.hasSum
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' k, u k)).sub h_sum
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp h_tail_tendsto (ε / 4) hε4)
  have hS_bound : (∑' k : {k : Mode3 // k ∉ S}, u k.1) < ε / 4 := by
    have h0 := hS S le_rfl
    have h_nn : 0 ≤ ∑' k : {k : Mode3 // k ∉ S}, u k.1 := tsum_nonneg (fun k => hu_nonneg k.1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nn] at h0
    exact h0
  have h_fin_deriv : HasDerivAt (fun t => ∑ k ∈ S, f k t) (∑ k ∈ S, f' k t₀) t₀ := by
    have h1 := HasDerivAt.sum (u := S) (fun k _ => hf_deriv k t₀)
    have h2 : (∑ k ∈ S, f k) = (fun t => ∑ k ∈ S, f k t) := by
      ext x; exact Finset.sum_apply x S f
    rwa [h2] at h1
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp h_fin_deriv) (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun {t} ht ht_ne => ?_⟩
  have h_fin_close : |slope (fun s => ∑ k ∈ S, f k s) t₀ t - ∑ k ∈ S, f' k t₀| < ε / 2 := by
    simpa only [Real.dist_eq] using hδ ht_ne ht
  have h_slope_bound : ∀ k : Mode3, |slope (f k) t₀ t| ≤ u k := by
    intro k
    rw [slope_def_field, abs_div]
    have h_mvt : |f k t - f k t₀| ≤ u k * |t - t₀| := by
      have h_diff : ∀ s ∈ segment ℝ t₀ t, DifferentiableAt ℝ (f k) s :=
        fun s _ => (hf_deriv k s).differentiableAt
      have h_der : ∀ s ∈ segment ℝ t₀ t, ‖deriv (f k) s‖ ≤ u k := by
        intro s _; rw [(hf_deriv k s).deriv, Real.norm_eq_abs]; exact hf'_bound k s
      have hm := Convex.norm_image_sub_le_of_norm_deriv_le h_diff h_der
        (convex_segment t₀ t) (left_mem_segment ℝ t₀ t) (right_mem_segment ℝ t₀ t)
      simpa only [Real.norm_eq_abs] using hm
    have h_pos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr ht_ne)
    rw [div_le_iff₀ h_pos]
    exact h_mvt
  have h_slope_tsum : slope (fun s => ∑' k, f k s) t₀ t = ∑' k, slope (f k) t₀ t := by
    simp only [slope, vsub_eq_sub, smul_eq_mul]
    rw [← (hf_sum t).tsum_sub (hf_sum t₀), ← tsum_mul_left]
  have h_slope_fin : slope (fun s => ∑ k ∈ S, f k s) t₀ t = ∑ k ∈ S, slope (f k) t₀ t := by
    simp only [slope, vsub_eq_sub, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]

  have h_sum_slope : Summable (fun k => slope (f k) t₀ t) :=
    Summable.of_norm_bounded hu (fun k => by rw [Real.norm_eq_abs]; exact h_slope_bound k)
  have h_sum_f' : Summable (fun k => f' k t₀) :=
    Summable.of_norm_bounded hu (fun k => by rw [Real.norm_eq_abs]; exact hf'_bound k t₀)
  have h_rem_slope : |(∑' k, slope (f k) t₀ t) - (∑ k ∈ S, slope (f k) t₀ t)| ≤
      ∑' k : {k : Mode3 // k ∉ S}, u k.1 := by
    have h_s1 := (h_sum_slope.sum_add_tsum_subtype_compl S).symm
    have h_eq1 : (∑' k, slope (f k) t₀ t) - (∑ k ∈ S, slope (f k) t₀ t) =
        ∑' k : {k : Mode3 // k ∉ S}, slope (f k.1) t₀ t := by linarith
    rw [h_eq1, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (h_sum_slope.norm.subtype _)).trans ?_
    exact (h_sum_slope.norm.subtype _).tsum_le_tsum (fun k => h_slope_bound k.1) (hu.subtype _)
  have h_rem_f' : |(∑' k, f' k t₀) - (∑ k ∈ S, f' k t₀)| ≤
      ∑' k : {k : Mode3 // k ∉ S}, u k.1 := by
    have h_s2 := (h_sum_f'.sum_add_tsum_subtype_compl S).symm
    have h_eq2 : (∑' k, f' k t₀) - (∑ k ∈ S, f' k t₀) =
        ∑' k : {k : Mode3 // k ∉ S}, f' k.1 t₀ := by linarith
    rw [h_eq2, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (h_sum_f'.norm.subtype _)).trans ?_
    exact (h_sum_f'.norm.subtype _).tsum_le_tsum (fun k => hf'_bound k.1 t₀) (hu.subtype _)
  rw [h_slope_fin] at h_fin_close
  set A := ∑' k, slope (f k) t₀ t
  set A_S := ∑ k ∈ S, slope (f k) t₀ t
  set B := ∑' k, f' k t₀
  set B_S := ∑ k ∈ S, f' k t₀
  set R := ∑' k : {k : Mode3 // k ∉ S}, u k.1
  have h_tri1 : |A - B| ≤ |A - A_S| + |A_S - B| := abs_sub_le A A_S B
  have h_tri2 : |A_S - B| ≤ |A_S - B_S| + |B_S - B| := abs_sub_le A_S B_S B
  rw [abs_sub_comm B_S B] at h_tri2
  rw [Real.dist_eq, h_slope_tsum]
  linarith



-- ============================================================================
-- 3. ПРОИЗВОДНАЯ ВДОЛЬ ЛИНИИ И ТЕОРЕМА ЛАГРАНЖА
-- ============================================================================

lemma hasDerivAt_update_of_line
    (F : Vec3 → ℝ) (dF_i : Vec3 → ℝ) (i : Fin 3) (z : Vec3)
    (h_dir : ∀ x : Vec3, HasDerivAt (fun t : ℝ => F (x + t • basisVec i)) (dF_i x) 0)
    (s : ℝ) :
    HasDerivAt (fun r : ℝ => F (Function.update z i r)) (dF_i (Function.update z i s)) s := by
  have h_line : ∀ r : ℝ, Function.update z i s + (r - s) • basisVec i = Function.update z i r := by
    intro r; ext j; fin_cases j <;> fin_cases i <;> simp [basisVec]
  have h2 : HasDerivAt (fun t : ℝ => F (Function.update z i s + t • basisVec i))
      (dF_i (Function.update z i s)) (s - s) := by
    rw [sub_self]
    exact h_dir (Function.update z i s)
  have h1 : HasDerivAt (fun r : ℝ => r - s) (1 : ℝ) s := (hasDerivAt_id s).sub_const s
  have h_comp : HasDerivAt
      ((fun t : ℝ => F (Function.update z i s + t • basisVec i)) ∘ (fun r : ℝ => r - s))
      (dF_i (Function.update z i s) * 1) s :=
    HasDerivAt.comp s h2 h1
  simpa only [Function.comp_def, h_line, mul_one] using h_comp


lemma coord_mvt_bound
    (F : Vec3 → ℝ) (dF_i : Vec3 → ℝ) (i : Fin 3) (z : Vec3) (a b ε : ℝ)
    (h_dir : ∀ x : Vec3, HasDerivAt (fun t : ℝ => F (x + t • basisVec i)) (dF_i x) 0)
    (h_bound : ∀ s ∈ segment ℝ a b, |dF_i (Function.update z i s) - dF_i z| ≤ ε) :

    |F (Function.update z i b) - F (Function.update z i a) - dF_i z * (b - a)| ≤ ε * |b - a| := by
  let g : ℝ → ℝ := fun r => F (Function.update z i r) - dF_i z * r
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (dF_i (Function.update z i s) - dF_i z) s := by
    intro s
    have h1 := hasDerivAt_update_of_line F dF_i i z h_dir s
    have h2 : HasDerivAt (fun r : ℝ => dF_i z * r) (dF_i z) s := by
      simpa using (hasDerivAt_id s).const_mul (dF_i z)
    exact h1.sub h2
  have hg : ∀ s ∈ segment ℝ a b, DifferentiableAt ℝ g s :=
    fun s _ => (hg_deriv s).differentiableAt
  have hg' : ∀ s ∈ segment ℝ a b, ‖deriv g s‖ ≤ ε := by
    intro s hs
    rw [(hg_deriv s).deriv, Real.norm_eq_abs]
    exact h_bound s hs
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le hg hg'
    (convex_segment a b) (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  dsimp [g] at hm
  have h_eq : F (Function.update z i b) - F (Function.update z i a) - dF_i z * (b - a) =
      F (Function.update z i b) - dF_i z * b - (F (Function.update z i a) - dF_i z * a) := by
    ring
  rw [h_eq]
  exact hm


-- ============================================================================
-- 4. СБОРКА `ContDiff ℝ 1` ИЗ НЕПРЕРЫВНЫХ ЧАСТНЫХ ПРОИЗВОДНЫХ
-- ============================================================================

theorem contDiff_one_of_continuous_partials
    (F : Vec3 → ℝ) (dF : Fin 3 → Vec3 → ℝ)
    (h_dir : ∀ (i : Fin 3) (x : Vec3),
      HasDerivAt (fun t : ℝ => F (x + t • basisVec i)) (dF i x) 0)
    (h_cont : ∀ i : Fin 3, Continuous (dF i)) :
    ContDiff ℝ 1 F := by
  let L_map : Vec3 → Vec3 →L[ℝ] ℝ := fun x =>
    (dF 0 x) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) +
    (dF 1 x) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) +
    (dF 2 x) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)
  have h_proj_apply : ∀ (j : Fin 3) (w : Vec3),
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) w = w j := by
    intro j w; simp [ContinuousLinearMap.proj_apply]
  have h_seg_dist : ∀ (a b s : ℝ), s ∈ segment ℝ a b → dist s a ≤ dist b a := by
    intro a b s hs
    rw [segment_eq_image] at hs
    rcases hs with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    simp only [Real.dist_eq, smul_eq_mul]
    have h_eq : (1 - θ) * a + θ * b - a = θ * (b - a) := by ring
    rw [h_eq, abs_mul, abs_of_nonneg hθ0]
    exact mul_le_of_le_one_left (abs_nonneg _) hθ1
  have h_has : ∀ x : Vec3, HasFDerivAt F (L_map x) x := by
    intro x
    rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
    intro ε hε
    have hε9 : 0 < ε / 9 := by linarith
    obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.continuousAt_iff.mp ((h_cont 0).continuousAt (x := x)) (ε / 9) hε9
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuousAt_iff.mp ((h_cont 1).continuousAt (x := x)) (ε / 9) hε9
    obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.continuousAt_iff.mp ((h_cont 2).continuousAt (x := x)) (ε / 9) hε9
    let δ := min δ0 (min δ1 δ2)
    have hδ_pos : 0 < δ := lt_min hδ0_pos (lt_min hδ1_pos hδ2_pos)
    filter_upwards [Metric.ball_mem_nhds x hδ_pos] with y hy
    have hy_dist : dist y x < δ := Metric.mem_ball.mp hy
    by_cases hyx : y = x
    · subst hyx; simp [hε]
    · have h_norm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      let z0 : Vec3 := Function.update x 0 (y 0)
      let z1 : Vec3 := Function.update z0 1 (y 1)
      have hz_x0 : Function.update x 0 (x 0) = x := by
        ext j; fin_cases j <;> simp
      have hz_x1 : Function.update z0 1 (x 1) = z0 := by
        ext j; fin_cases j <;> simp [z0]
      have hz_x2 : Function.update z1 2 (x 2) = z1 := by
        ext j; fin_cases j <;> simp [z1, z0]
      have hz_y2 : Function.update z1 2 (y 2) = y := by
        ext j; fin_cases j <;> simp [z1, z0]
      have hy0_d : dist (y 0) (x 0) < δ := lt_of_le_of_lt (dist_le_pi_dist y x 0) hy_dist
      have hy1_d : dist (y 1) (x 1) < δ := lt_of_le_of_lt (dist_le_pi_dist y x 1) hy_dist
      have hy2_d : dist (y 2) (x 2) < δ := lt_of_le_of_lt (dist_le_pi_dist y x 2) hy_dist
      have hd1 : δ ≤ δ1 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hd2 : δ ≤ δ2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have h_d1_z0 : |dF 1 z0 - dF 1 x| ≤ ε / 9 := by
        rw [← Real.dist_eq]; refine le_of_lt (hδ1 ?_)
        rw [dist_pi_lt_iff hδ1_pos]; intro j; fin_cases j
        · simp [z0]; exact lt_of_lt_of_le hy0_d hd1
        · simp [z0]; exact hδ1_pos
        · simp [z0]; exact hδ1_pos
      have h_d2_z1 : |dF 2 z1 - dF 2 x| ≤ ε / 9 := by
        rw [← Real.dist_eq]; refine le_of_lt (hδ2 ?_)
        rw [dist_pi_lt_iff hδ2_pos]; intro j; fin_cases j
        · simp [z1, z0]; exact lt_of_lt_of_le hy0_d hd2
        · simp [z1, z0]; exact lt_of_lt_of_le hy1_d hd2
        · simp [z1, z0]; exact hδ2_pos
      have h_b0 : |F z0 - F x - dF 0 x * (y 0 - x 0)| ≤ (ε / 9) * |y 0 - x 0| := by
        have h_m := coord_mvt_bound F (dF 0) 0 x (x 0) (y 0) (ε / 9) (h_dir 0) (fun s hs => by
          rw [← Real.dist_eq]
          refine le_of_lt (hδ0 ?_)
          rw [dist_pi_lt_iff hδ0_pos]
          intro j; fin_cases j
          · simp
            exact lt_of_le_of_lt (h_seg_dist (x 0) (y 0) s hs)
              (lt_of_lt_of_le hy0_d (min_le_left _ _))
          · simp; exact hδ0_pos
          · simp; exact hδ0_pos)
        rwa [hz_x0] at h_m
      have h_b1 : |F z1 - F z0 - dF 1 x * (y 1 - x 1)| ≤ (ε / 3) * |y 1 - x 1| := by
        have h_m := coord_mvt_bound F (dF 1) 1 z0 (x 1) (y 1) (2 * ε / 9) (h_dir 1) (fun s hs => by
          have h_sx : |dF 1 (Function.update z0 1 s) - dF 1 x| ≤ ε / 9 := by
            rw [← Real.dist_eq]; refine le_of_lt (hδ1 ?_)
            rw [dist_pi_lt_iff hδ1_pos]
            intro j; fin_cases j
            · simp [z0]; exact lt_of_lt_of_le hy0_d hd1
            · simp [z0]
              exact lt_of_le_of_lt (h_seg_dist (x 1) (y 1) s hs) (lt_of_lt_of_le hy1_d hd1)
            · simp [z0]; exact hδ1_pos
          have h_tr := abs_sub_le (dF 1 (Function.update z0 1 s)) (dF 1 x) (dF 1 z0)
          rw [abs_sub_comm (dF 1 x) (dF 1 z0)] at h_tr
          linarith)
        rw [hz_x1] at h_m
        have h_alg : F z1 - F z0 - dF 1 x * (y 1 - x 1) =
            (F z1 - F z0 - dF 1 z0 * (y 1 - x 1)) + (dF 1 z0 - dF 1 x) * (y 1 - x 1) := by ring
        rw [h_alg]
        calc |(F z1 - F z0 - dF 1 z0 * (y 1 - x 1)) + (dF 1 z0 - dF 1 x) * (y 1 - x 1)|
            ≤ |F z1 - F z0 - dF 1 z0 * (y 1 - x 1)| + |(dF 1 z0 - dF 1 x) * (y 1 - x 1)| := abs_add_le _ _
          _ ≤ (2 * ε / 9) * |y 1 - x 1| + (ε / 9) * |y 1 - x 1| := by
              rw [abs_mul]; nlinarith [abs_nonneg (y 1 - x 1)]
          _ = (ε / 3) * |y 1 - x 1| := by ring
      have h_b2 : |F y - F z1 - dF 2 x * (y 2 - x 2)| ≤ (ε / 3) * |y 2 - x 2| := by
        have h_m := coord_mvt_bound F (dF 2) 2 z1 (x 2) (y 2) (2 * ε / 9) (h_dir 2) (fun s hs => by
          have h_sx : |dF 2 (Function.update z1 2 s) - dF 2 x| ≤ ε / 9 := by
            rw [← Real.dist_eq]; refine le_of_lt (hδ2 ?_)
            rw [dist_pi_lt_iff hδ2_pos]
            intro j; fin_cases j
            · simp [z1, z0]; exact lt_of_lt_of_le hy0_d hd2
            · simp [z1, z0]; exact lt_of_lt_of_le hy1_d hd2
            · simp [z1, z0]
              exact lt_of_le_of_lt (h_seg_dist (x 2) (y 2) s hs) (lt_of_lt_of_le hy2_d hd2)
          have h_tr := abs_sub_le (dF 2 (Function.update z1 2 s)) (dF 2 x) (dF 2 z1)
          rw [abs_sub_comm (dF 2 x) (dF 2 z1)] at h_tr
          linarith)
        rw [hz_x2, hz_y2] at h_m
        have h_alg : F y - F z1 - dF 2 x * (y 2 - x 2) =
            (F y - F z1 - dF 2 z1 * (y 2 - x 2)) + (dF 2 z1 - dF 2 x) * (y 2 - x 2) := by ring
        rw [h_alg]
        calc |(F y - F z1 - dF 2 z1 * (y 2 - x 2)) + (dF 2 z1 - dF 2 x) * (y 2 - x 2)|
            ≤ |F y - F z1 - dF 2 z1 * (y 2 - x 2)| + |(dF 2 z1 - dF 2 x) * (y 2 - x 2)| := abs_add_le _ _
          _ ≤ (2 * ε / 9) * |y 2 - x 2| + (ε / 9) * |y 2 - x 2| := by
              rw [abs_mul]; nlinarith [abs_nonneg (y 2 - x 2)]
          _ = (ε / 3) * |y 2 - x 2| := by ring
      have h_id : F y - F x - L_map x (y - x) =
          (F z0 - F x - dF 0 x * (y 0 - x 0)) +
          (F z1 - F z0 - dF 1 x * (y 1 - x 1)) +
          (F y - F z1 - dF 2 x * (y 2 - x 2)) := by
        dsimp [L_map]
        simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul]
        ring
      have h_c0 : |y 0 - x 0| ≤ ‖y - x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - x) 0
      have h_c1 : |y 1 - x 1| ≤ ‖y - x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - x) 1
      have h_c2 : |y 2 - x 2| ≤ ‖y - x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - x) 2
      have h_num : ‖F y - F x - L_map x (y - x)‖ ≤ (7 * ε / 9) * ‖y - x‖ := by
        rw [h_id, Real.norm_eq_abs]
        have h_t1 := abs_add_le ((F z0 - F x - dF 0 x * (y 0 - x 0)) +
          (F z1 - F z0 - dF 1 x * (y 1 - x 1))) (F y - F z1 - dF 2 x * (y 2 - x 2))
        have h_t2 := abs_add_le (F z0 - F x - dF 0 x * (y 0 - x 0))
          (F z1 - F z0 - dF 1 x * (y 1 - x 1))
        nlinarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      calc ‖y - x‖⁻¹ * ‖F y - F x - L_map x (y - x)‖
          ≤ ‖y - x‖⁻¹ * ((7 * ε / 9) * ‖y - x‖) :=
            mul_le_mul_of_nonneg_left h_num (by positivity)
        _ = 7 * ε / 9 := by
            rw [mul_comm (‖y - x‖⁻¹), mul_assoc, mul_inv_cancel₀ (ne_of_gt h_norm_pos), mul_one]
        _ < ε := by linarith
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (h_has x).differentiableAt, ?_⟩
  have h_eq : fderiv ℝ F = L_map := by
    ext x v; exact congrArg (fun L => L v) (h_has x).fderiv
  rw [h_eq]
  dsimp [L_map]
  exact (((h_cont 0).smul continuous_const).add ((h_cont 1).smul continuous_const)).add
    ((h_cont 2).smul continuous_const)

end NavierStokesSpectralPoissonWitness
