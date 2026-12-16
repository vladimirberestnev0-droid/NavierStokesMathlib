import NavierStokesMathlib.Layer1_Foundations.GeometryAndPoincare.Core
import NavierStokesMathlib.Layer1_Foundations.GeometryAndPoincare.Poincare3DFubini
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Real MeasureTheory intervalIntegral Set

namespace NavierStokesCube3PoincareClosed

abbrev Vec3 := Fin 3 → ℝ
abbrev CrossSection := ℝ × ℝ

def Cube3 (L : ℝ) : Set Vec3 :=
  Set.pi univ (fun _ : Fin 3 => Icc 0 L)

noncomputable def enstrophyCube (L : ℝ) (ω_s : Vec3 → Vec3) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Cube3 L, ‖ω_s x‖ ^ 2

noncomputable def palinstrophyCube (L : ℝ) (norm_grad_sq : Vec3 → ℝ) : ℝ :=
  ∫ x in Cube3 L, norm_grad_sq x

-- ============================================================================
-- 1. ОБОБЩЁННОЕ 1D-НЕРАВЕНСТВО ПУАНКАРЕ (БЕЗ УСЛОВИЯ ДИРИХЛЕ НА ГРАНИЦЕ)
-- ============================================================================

theorem cauchy_schwarz_subinterval
    (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun t => f t ^ 2) volume a b) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  set I := ∫ t in a..b, f t
  set J := ∫ t in a..b, f t ^ 2
  set len := b - a
  have h_nonneg : 0 ≤ ∫ t in a..b, (len * f t - I) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
  have h_expand : ∀ t, (len * f t - I) ^ 2 = len ^ 2 * f t ^ 2 - (2 * len * I) * f t + I ^ 2 := by
    intro t; ring
  simp_rw [h_expand] at h_nonneg
  have h_int1 : IntervalIntegrable (fun t => len ^ 2 * f t ^ 2) volume a b := hf2.const_mul (len ^ 2)
  have h_int2 : IntervalIntegrable (fun t => (2 * len * I) * f t) volume a b := hf.const_mul (2 * len * I)
  rw [intervalIntegral.integral_add (h_int1.sub h_int2) intervalIntegrable_const,
      intervalIntegral.integral_sub h_int1 h_int2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,
      smul_eq_mul] at h_nonneg
  have h_alg : 0 ≤ len * (len * J - I ^ 2) := by
    linarith [show len ^ 2 * J - 2 * len * I * I + (b - a) * I ^ 2 = len * (len * J - I ^ 2) by
      dsimp [len]; ring]
  by_cases hlen0 : len = 0
  · have hab_eq : b = a := sub_eq_zero.mp hlen0
    subst hab_eq
    simp [I, len]
  · have hlen_pos : 0 < len := lt_of_le_of_ne (sub_nonneg.mpr hab) (Ne.symm hlen0)
    have h_diff_nonneg : 0 ≤ len * J - I ^ 2 := nonneg_of_mul_nonneg_right h_alg hlen_pos
    linarith


theorem poincare_1d_interior_zero
    (g g' : ℝ → Vec3) (L c : ℝ)
    (hc0 : 0 ≤ c) (hcL : c ≤ L)
    (hgc : g c = 0)
    (h_deriv : ∀ t ∈ uIcc 0 L, HasDerivAt g (g' t) t)
    (h_int_g : IntervalIntegrable (fun x => ‖g x‖ ^ 2) volume 0 L)
    (h_int_g' : IntervalIntegrable g' volume 0 L)
    (h_int_sq : IntervalIntegrable (fun t => ‖g' t‖ ^ 2) volume 0 L) :
    (∫ x in (0 : ℝ)..L, ‖g x‖ ^ 2) ≤ L ^ 2 * ∫ t in (0 : ℝ)..L, ‖g' t‖ ^ 2 := by
  have hL : 0 ≤ L := le_trans hc0 hcL
  have h_pt : ∀ x ∈ Icc 0 L, ‖g x‖ ^ 2 ≤ L * ∫ t in (0 : ℝ)..L, ‖g' t‖ ^ 2 := by
    intro x hx
    rcases le_total c x with hcx | hxc
    · have h_sub : uIcc c x ⊆ uIcc 0 L := by
        rw [uIcc_of_le hcx, uIcc_of_le hL]
        exact Icc_subset_Icc hc0 hx.2
      have h_ftc : (∫ t in c..x, g' t) = g x - g c :=
        integral_eq_sub_of_hasDerivAt (fun t ht => h_deriv t (h_sub ht)) (h_int_g'.mono_set h_sub)
      rw [hgc, sub_zero] at h_ftc
      have h_norm : ‖g x‖ ≤ ∫ t in c..x, ‖g' t‖ := by
        rw [← h_ftc]; exact intervalIntegral.norm_integral_le_integral_norm hcx
      have h_sq : ‖g x‖ ^ 2 ≤ (∫ t in c..x, ‖g' t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h_norm 2
      have h_cs := cauchy_schwarz_subinterval (fun t => ‖g' t‖) c x hcx
        (h_int_g'.mono_set h_sub).norm (h_int_sq.mono_set h_sub)
      have h_mono : (∫ t in c..x, ‖g' t‖ ^ 2) ≤ ∫ t in (0 : ℝ)..L, ‖g' t‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hcx, intervalIntegral.integral_of_le hL]
        exact MeasureTheory.setIntegral_mono_set h_int_sq.1
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
          (Filter.Eventually.of_forall (fun _ h => ⟨lt_of_le_of_lt hc0 h.1, le_trans h.2 hx.2⟩))
      have h_len_le : x - c ≤ L := by linarith [hx.2]
      have h_int_nonneg : 0 ≤ ∫ t in c..x, ‖g' t‖ ^ 2 :=
        intervalIntegral.integral_nonneg hcx (fun _ _ => sq_nonneg _)
      have h_mul := mul_le_mul h_len_le h_mono h_int_nonneg hL
      linarith
    · have h_sub : uIcc x c ⊆ uIcc 0 L := by
        rw [uIcc_of_le hxc, uIcc_of_le hL]
        exact Icc_subset_Icc hx.1 hcL
      have h_ftc : (∫ t in x..c, g' t) = g c - g x :=
        integral_eq_sub_of_hasDerivAt (fun t ht => h_deriv t (h_sub ht)) (h_int_g'.mono_set h_sub)
      rw [hgc, zero_sub] at h_ftc
      have h_norm : ‖g x‖ ≤ ∫ t in x..c, ‖g' t‖ := by
        have h_n : ‖-g x‖ = ‖g x‖ := norm_neg _
        rw [← h_n, ← h_ftc]
        exact intervalIntegral.norm_integral_le_integral_norm hxc
      have h_sq : ‖g x‖ ^ 2 ≤ (∫ t in x..c, ‖g' t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h_norm 2
      have h_cs := cauchy_schwarz_subinterval (fun t => ‖g' t‖) x c hxc
        (h_int_g'.mono_set h_sub).norm (h_int_sq.mono_set h_sub)
      have h_mono : (∫ t in x..c, ‖g' t‖ ^ 2) ≤ ∫ t in (0 : ℝ)..L, ‖g' t‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hxc, intervalIntegral.integral_of_le hL]
        exact MeasureTheory.setIntegral_mono_set h_int_sq.1
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
          (Filter.Eventually.of_forall (fun _ h => ⟨lt_of_le_of_lt hx.1 h.1, le_trans h.2 hcL⟩))
      have h_len_le : c - x ≤ L := by linarith [hx.1]
      have h_int_nonneg : 0 ≤ ∫ t in x..c, ‖g' t‖ ^ 2 :=
        intervalIntegral.integral_nonneg hxc (fun _ _ => sq_nonneg _)
      have h_mul := mul_le_mul h_len_le h_mono h_int_nonneg hL
      linarith
  have h_int_le := intervalIntegral.integral_mono_on hL h_int_g intervalIntegrable_const h_pt
  rw [intervalIntegral.integral_const, smul_eq_mul] at h_int_le
  have h_eq : (L - 0) * (L * ∫ t in (0 : ℝ)..L, ‖g' t‖ ^ 2) = L ^ 2 * ∫ t in (0 : ℝ)..L, ‖g' t‖ ^ 2 := by
    ring
  linarith

-- ============================================================================
-- 2. ТОЧНОЕ СОХРАНЕНИЕ МЕРЫ МЕЖДУ `Cube3 L` И `ℝ × (ℝ × ℝ)`
-- ============================================================================

def cubeToProd (x : Vec3) : ℝ × CrossSection :=
  (x 0, (x 1, x 2))

def prodToCube (p : ℝ × CrossSection) : Vec3 :=
  ![p.1, p.2.1, p.2.2]

lemma cubeToProd_left_inv (x : Vec3) : prodToCube (cubeToProd x) = x := by
  ext i
  fin_cases i <;> rfl

lemma cubeToProd_right_inv (p : ℝ × CrossSection) : cubeToProd (prodToCube p) = p := by
  rcases p with ⟨x0, x1, x2⟩
  rfl

lemma mem_Cube3_iff (L : ℝ) (x : Vec3) :
    x ∈ Cube3 L ↔ x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 L ∧ x 2 ∈ Icc 0 L := by
  unfold Cube3
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> assumption

lemma measurable_cubeToProd : Measurable cubeToProd :=
  (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))

lemma measurable_prodToCube : Measurable prodToCube := by
  rw [measurable_pi_iff]
  intro i
  fin_cases i
  · exact measurable_fst
  · exact measurable_fst.comp measurable_snd
  · exact measurable_snd.comp measurable_snd

/-- Сохранение меры Лебега между `Fin 3 → ℝ` и `ℝ × (ℝ × ℝ)` -/
lemma volume_preserving_cubeToProd :
    MeasurePreserving cubeToProd (volume : Measure Vec3)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  have h1 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  have h3 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 1 => ℝ) 0
  have h0 : MeasurePreserving (fun f : Fin 1 → ℝ => f 0) (volume : Measure (Fin 1 → ℝ)) volume := by
    refine ⟨measurable_pi_apply 0, ?_⟩
    have h3_map := h3.map_eq
    have h_map_fst : Measure.map (fun f : Fin 1 → ℝ => f 0) (volume : Measure (Fin 1 → ℝ)) =
        Measure.map Prod.fst (Measure.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 => ℝ) 0) volume) := by
      rw [Measure.map_map measurable_fst (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 => ℝ) 0).measurable]
      rfl
    rw [h_map_fst, h3_map]
    haveI : IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ)) :=
      ⟨by change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ = 1; simp⟩
    exact MeasureTheory.measurePreserving_fst.map_eq
  have h23 : MeasurePreserving (fun y : Fin 2 → ℝ => (y 0, y 1))
      (volume : Measure (Fin 2 → ℝ)) ((volume : Measure ℝ).prod volume) := by
    have h_prod := (MeasurePreserving.id (volume : Measure ℝ)).prod h0
    have h_comp := h_prod.comp h2
    refine ⟨(measurable_pi_apply 0).prodMk (measurable_pi_apply 1), ?_⟩
    have h_map : (fun y : Fin 2 → ℝ => (y 0, y 1)) =
        (Prod.map id (fun f : Fin 1 → ℝ => f 0)) ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0) := by
      ext y <;> rfl
    rw [h_map]
    exact h_comp.map_eq
  have h_prod123 := (MeasurePreserving.id (volume : Measure ℝ)).prod h23
  have h_comp123 := h_prod123.comp h1
  refine ⟨measurable_cubeToProd, ?_⟩
  have h_map123 : cubeToProd =
      (Prod.map id (fun y : Fin 2 → ℝ => (y 0, y 1))) ∘
        ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) := by
    ext x <;> rfl
  rw [h_map123]
  exact h_comp123.map_eq

lemma intervalIntegral_eq_restrict_Icc
    (f : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) :
    (∫ x in (0 : ℝ)..L, f x) = ∫ x : ℝ, f x ∂(volume.restrict (Icc 0 L)) := by
  rw [intervalIntegral.integral_of_le hL, MeasureTheory.restrict_Ioc_eq_restrict_Icc]

theorem integral_Cube3_eq_prod
    (L : ℝ) (f : Vec3 → ℝ) :
    (∫ x in Cube3 L, f x) =
    ∫ p : ℝ × CrossSection, f (prodToCube p) ∂
      ((volume.restrict (Icc 0 L)).prod ((volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 L)))) := by

  have h_preimage : cubeToProd ⁻¹' (Icc 0 L ×ˢ (Icc 0 L ×ˢ Icc 0 L)) = Cube3 L := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, cubeToProd, mem_Cube3_iff]
  have h_mp_restrict :
      MeasurePreserving cubeToProd
        ((volume : Measure Vec3).restrict (Cube3 L))
        (((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)).restrict
          (Icc 0 L ×ˢ (Icc 0 L ×ˢ Icc 0 L))) := by
    rw [← h_preimage]
    exact volume_preserving_cubeToProd.restrict_preimage
      (MeasurableSet.prod measurableSet_Icc (MeasurableSet.prod measurableSet_Icc measurableSet_Icc))
  rw [← MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.prod_restrict] at h_mp_restrict
  have h_emb : MeasurableEmbedding cubeToProd := by
    let e : Vec3 ≃ᵐ ℝ × CrossSection := {
      toFun := cubeToProd
      invFun := prodToCube
      left_inv := cubeToProd_left_inv
      right_inv := cubeToProd_right_inv
      measurable_toFun := measurable_cubeToProd
      measurable_invFun := measurable_prodToCube
    }
    exact e.measurableEmbedding
  have h_eq := h_mp_restrict.integral_comp h_emb (fun p => f (prodToCube p))
  simp only [cubeToProd_left_inv] at h_eq
  exact h_eq




-- ============================================================================
-- 3. ФИНАЛЬНАЯ ТЕОРЕМА: 3D ПУАНКАРЕ НА ТОЧНОМ Cube3 L БЕЗ УСЛОВИЯ ДИРИХЛЕ
-- ============================================================================

theorem poincare_3d_Cube3_closed
    (L : ℝ) (hL : 0 < L)
    (ω_s d0_omega_s : Vec3 → Vec3)
    (norm_grad_sq : Vec3 → ℝ)
    (h_interior_zero : ∀ y : CrossSection, ∃ c ∈ Icc 0 L, ω_s (prodToCube (c, y)) = 0)
    (h_slice_deriv : ∀ (y : CrossSection) (x₀ : ℝ), x₀ ∈ uIcc 0 L →
      HasDerivAt (fun t => ω_s (prodToCube (t, y))) (d0_omega_s (prodToCube (x₀, y))) x₀)
    (h_partial_le_grad : ∀ x : Vec3, ‖d0_omega_s x‖ ^ 2 ≤ norm_grad_sq x)
    (h_int_omega : Integrable (fun p : ℝ × CrossSection => ‖ω_s (prodToCube p)‖ ^ 2)
      ((volume.restrict (Icc 0 L)).prod ((volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 L)))))
    (h_int_grad : Integrable (fun p : ℝ × CrossSection => norm_grad_sq (prodToCube p))
      ((volume.restrict (Icc 0 L)).prod ((volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 L)))))
    (h_slice_int_omega : ∀ y : CrossSection,
      IntervalIntegrable (fun x₀ => ‖ω_s (prodToCube (x₀, y))‖ ^ 2) volume 0 L)
    (h_slice_int_dω : ∀ y : CrossSection,
      IntervalIntegrable (fun x₀ => d0_omega_s (prodToCube (x₀, y))) volume 0 L)
    (h_slice_int_dω_sq : ∀ y : CrossSection,
      IntervalIntegrable (fun x₀ => ‖d0_omega_s (prodToCube (x₀, y))‖ ^ 2) volume 0 L)
    (h_slice_int_grad : ∀ y : CrossSection,
      IntervalIntegrable (fun x₀ => norm_grad_sq (prodToCube (x₀, y))) volume 0 L) :
    (1 / L ^ 2) * enstrophyCube L ω_s ≤ palinstrophyCube L norm_grad_sq := by
  unfold enstrophyCube palinstrophyCube
  rw [integral_Cube3_eq_prod L (fun x => ‖ω_s x‖ ^ 2),
      integral_Cube3_eq_prod L norm_grad_sq]

  have hL_nonneg : 0 ≤ L := le_of_lt hL
  let μ_line : Measure ℝ := volume.restrict (Icc 0 L)
  let μ_plane : Measure CrossSection := (volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 L))
  have h_1d_slice : ∀ y : CrossSection,
      (∫ x₀ : ℝ, ‖ω_s (prodToCube (x₀, y))‖ ^ 2 ∂μ_line) ≤
      L ^ 2 * (∫ x₀ : ℝ, norm_grad_sq (prodToCube (x₀, y)) ∂μ_line) := by
    intro y
    obtain ⟨c, hc, hgc⟩ := h_interior_zero y
    have h1 := poincare_1d_interior_zero
      (fun x₀ => ω_s (prodToCube (x₀, y)))
      (fun x₀ => d0_omega_s (prodToCube (x₀, y)))
      L c hc.1 hc.2 hgc (h_slice_deriv y)
      (h_slice_int_omega y) (h_slice_int_dω y) (h_slice_int_dω_sq y)
    have h2 : (∫ x₀ in (0 : ℝ)..L, ‖d0_omega_s (prodToCube (x₀, y))‖ ^ 2) ≤
              ∫ x₀ in (0 : ℝ)..L, norm_grad_sq (prodToCube (x₀, y)) :=
      intervalIntegral.integral_mono_on hL_nonneg (h_slice_int_dω_sq y) (h_slice_int_grad y)
        (fun x₀ _ => h_partial_le_grad (prodToCube (x₀, y)))
    have h3 : (∫ x₀ in (0 : ℝ)..L, ‖ω_s (prodToCube (x₀, y))‖ ^ 2) ≤
              L ^ 2 * ∫ x₀ in (0 : ℝ)..L, norm_grad_sq (prodToCube (x₀, y)) := by
      have hm := mul_le_mul_of_nonneg_left h2 (sq_nonneg L)
      linarith
    dsimp [μ_line]
    rw [← intervalIntegral_eq_restrict_Icc _ L hL_nonneg,
        ← intervalIntegral_eq_restrict_Icc _ L hL_nonneg]
    exact h3
  have h_fubini_omega := MeasureTheory.integral_prod_symm
    (fun p : ℝ × CrossSection => ‖ω_s (prodToCube p)‖ ^ 2) h_int_omega
  have h_fubini_grad := MeasureTheory.integral_prod_symm
    (fun p : ℝ × CrossSection => norm_grad_sq (prodToCube p)) h_int_grad
  have h_plane_mono := MeasureTheory.integral_mono
    h_int_omega.integral_prod_right
    (h_int_grad.integral_prod_right.const_mul (L ^ 2))
    h_1d_slice
  rw [MeasureTheory.integral_const_mul, ← h_fubini_omega, ← h_fubini_grad] at h_plane_mono
  have h_vol_nonneg : 0 ≤ ∫ p : ℝ × CrossSection, ‖ω_s (prodToCube p)‖ ^ 2 ∂(μ_line.prod μ_plane) :=
    MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  have h_half_le :
      (1 / 2 : ℝ) * (∫ p : ℝ × CrossSection, ‖ω_s (prodToCube p)‖ ^ 2 ∂(μ_line.prod μ_plane)) ≤
      L ^ 2 * (∫ p : ℝ × CrossSection, norm_grad_sq (prodToCube p) ∂(μ_line.prod μ_plane)) := by
    linarith
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL
  have h_mul := mul_le_mul_of_nonneg_left h_half_le (show 0 ≤ 1 / L ^ 2 by positivity)
  have h_cancel :
      (1 / L ^ 2) * (L ^ 2 * ∫ p : ℝ × CrossSection, norm_grad_sq (prodToCube p) ∂(μ_line.prod μ_plane)) =
      ∫ p : ℝ × CrossSection, norm_grad_sq (prodToCube p) ∂(μ_line.prod μ_plane) := by
    field_simp
  linarith

end NavierStokesCube3PoincareClosed

#print axioms NavierStokesCube3PoincareClosed.poincare_3d_Cube3_closed
#eval IO.println "✅ ОБА ОГРАНИЧЕНИЯ ЗАКРЫТЫ: 3D Пуанкаре на точном Cube3 L без граничного условия Дирихле доказан без sorry!"
