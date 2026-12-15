import Mathlib.Data.Real.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Real Set Finset BigOperators

namespace NavierStokesEpsteinZeta

/-- Трёхмерная целочисленная решётка частот k ∈ ℤ³ -/
abbrev Lattice3 := Fin 3 → ℤ

/-- Квадрат евклидовой нормы волнового вектора: |k|² = k₀² + k₁² + k₂² -/
def latticeNormSq (k : Lattice3) : ℝ :=
  (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2

/-- Член 3D дзета-функции Эпштейна при s = 2:
    epsteinTerm k = |k|⁻⁴ для k ≠ 0 и 0 для k = 0 -/
noncomputable def epsteinTerm (k : Lattice3) : ℝ :=
  if k = 0 then 0 else 1 / (latticeNormSq k) ^ 2

lemma epsteinTerm_nonneg (k : Lattice3) : 0 ≤ epsteinTerm k := by
  unfold epsteinTerm
  split_ifs <;> positivity

/-- Бесконечная норма (радиус кубической оболочки) узла k ∈ ℤ³:
    ‖k‖_∞ = max(|k₀|, |k₁|, |k₂|) -/
def shellRadius (k : Lattice3) : ℕ :=
  max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs)

lemma shellRadius_eq_zero_iff (k : Lattice3) : shellRadius k = 0 ↔ k = 0 := by
  unfold shellRadius
  simp only [Nat.max_eq_zero_iff, Int.natAbs_eq_zero]
  constructor
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i <;> assumption
  · intro hk
    subst hk
    simp

lemma natAbs_cast_sq (z : ℤ) : ((z.natAbs : ℝ)) ^ 2 = (z : ℝ) ^ 2 := by
  have h1 : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [h1, sq_abs]

lemma latticeNormSq_ge_shell_sq (k : Lattice3) :
    (shellRadius k : ℝ) ^ 2 ≤ latticeNormSq k := by
  unfold shellRadius latticeNormSq
  have h0 : ((k 0).natAbs : ℝ) ^ 2 ≤ (k 0 : ℝ) ^ 2 := by rw [natAbs_cast_sq]
  have h1 : ((k 1).natAbs : ℝ) ^ 2 ≤ (k 1 : ℝ) ^ 2 := by rw [natAbs_cast_sq]
  have h2 : ((k 2).natAbs : ℝ) ^ 2 ≤ (k 2 : ℝ) ^ 2 := by rw [natAbs_cast_sq]
  have hp0 : 0 ≤ ((k 0).natAbs : ℝ) ^ 2 := sq_nonneg _
  have hp1 : 0 ≤ ((k 1).natAbs : ℝ) ^ 2 := sq_nonneg _
  have hp2 : 0 ≤ ((k 2).natAbs : ℝ) ^ 2 := sq_nonneg _
  rcases le_total (k 1).natAbs (k 2).natAbs with h12 | h21
  · rw [max_eq_right h12]
    rcases le_total (k 0).natAbs (k 2).natAbs with h02 | h20
    · rw [max_eq_right h02]; linarith
    · rw [max_eq_left h20]; linarith
  · rw [max_eq_left h21]
    rcases le_total (k 0).natAbs (k 1).natAbs with h01 | h10
    · rw [max_eq_right h01]; linarith
    · rw [max_eq_left h10]; linarith

/-- Кубический ящик [-n, n]³ в ℤ³ -/
noncomputable def latticeBox (n : ℕ) : Finset Lattice3 :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(n : ℤ)) (n : ℤ))

/-- Кубическая оболочка ‖k‖_∞ = n -/
noncomputable def latticeShell (n : ℕ) : Finset Lattice3 :=
  (latticeBox n).filter (fun k => shellRadius k = n)

lemma mem_latticeShell_iff (n : ℕ) (k : Lattice3) :
    k ∈ latticeShell n ↔ shellRadius k = n := by
  unfold latticeShell latticeBox
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h i
  have hi : (k i).natAbs ≤ n := by
    rw [← h]
    unfold shellRadius
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have habs : |k i| ≤ (n : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hi
  exact abs_le.mp habs

/-- Вспомогательная вставка значения s на позицию j ∈ Fin 3 из 2D-вектора y : Fin 2 → ℤ -/
def insertCoord (j : Fin 3) (s : ℤ) (y : Fin 2 → ℤ) : Lattice3 :=
  match j with
  | 0 => ![s, y 0, y 1]
  | 1 => ![y 0, s, y 1]
  | 2 => ![y 0, y 1, s]

/-- Оценка числа узлов на кубической оболочке ‖k‖_∞ = n: #(latticeShell n) ≤ 6 * (2n + 1)² -/
lemma card_latticeShell_le (n : ℕ) :
    (latticeShell n).card ≤ 6 * (2 * n + 1) ^ 2 := by
  let face (j : Fin 3) (s : ℤ) : Finset Lattice3 :=
    (latticeBox n).filter (fun k => k j = s)
  have h_sub : latticeShell n ⊆
      face 0 n ∪ face 0 (-n) ∪ face 1 n ∪ face 1 (-n) ∪ face 2 n ∪ face 2 (-n) := by
    intro k hk
    have h_box : k ∈ latticeBox n := (Finset.mem_filter.mp hk).1
    have h_rad : shellRadius k = n := (Finset.mem_filter.mp hk).2
    unfold shellRadius at h_rad
    simp only [Finset.mem_union, Finset.mem_filter, h_box, true_and, face]
    have h_cases : (k 0).natAbs = n ∨ (k 1).natAbs = n ∨ (k 2).natAbs = n := by
      rcases max_cases (k 0).natAbs (max (k 1).natAbs (k 2).natAbs) with ⟨hA, _⟩ | ⟨hA, _⟩
      · left; linarith
      · right
        rcases max_cases (k 1).natAbs (k 2).natAbs with ⟨hB, _⟩ | ⟨hB, _⟩
        · left; linarith
        · right; linarith
    rcases h_cases with h0 | h1 | h2
    · rcases Int.natAbs_eq_iff.mp h0 with h | h <;> simp [h]
    · rcases Int.natAbs_eq_iff.mp h1 with h | h <;> simp [h]
    · rcases Int.natAbs_eq_iff.mp h2 with h | h <;> simp [h]
  let box2D : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-(n : ℤ)) (n : ℤ))
  have h_face_card : ∀ (j : Fin 3) (s : ℤ), (face j s).card ≤ (2 * n + 1) ^ 2 := by
    intro j s
    have h_img : face j s ⊆ box2D.image (insertCoord j s) := by
      intro k hk
      simp only [Finset.mem_filter, latticeBox, Fintype.mem_piFinset, Finset.mem_Icc, face] at hk
      simp only [Finset.mem_image, box2D, Fintype.mem_piFinset, Finset.mem_Icc]
      fin_cases j
      · refine ⟨![k 1, k 2], fun m => by fin_cases m <;> exact hk.1 _, ?_⟩
        ext i; fin_cases i <;> simp [insertCoord, hk.2.symm]
      · refine ⟨![k 0, k 2], fun m => by fin_cases m <;> exact hk.1 _, ?_⟩
        ext i; fin_cases i <;> simp [insertCoord, hk.2.symm]
      · refine ⟨![k 0, k 1], fun m => by fin_cases m <;> exact hk.1 _, ?_⟩
        ext i; fin_cases i <;> simp [insertCoord, hk.2.symm]

    calc
      (face j s).card ≤ (box2D.image (insertCoord j s)).card := Finset.card_le_card h_img
      _ ≤ box2D.card := Finset.card_image_le
      _ = (Finset.Icc (-(n : ℤ)) (n : ℤ)).card ^ 2 := by simp [box2D]
      _ = (2 * n + 1) ^ 2 := by
          rw [Int.card_Icc]
          have h_z : (n : ℤ) + 1 - -(n : ℤ) = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [h_z, Int.toNat_natCast]
  calc
    (latticeShell n).card
      ≤ (face 0 n ∪ face 0 (-n) ∪ face 1 n ∪ face 1 (-n) ∪ face 2 n ∪ face 2 (-n)).card :=
        Finset.card_le_card h_sub
    _ ≤ (face 0 n).card + (face 0 (-n)).card + (face 1 n).card +
        (face 1 (-n)).card + (face 2 n).card + (face 2 (-n)).card := by
        have u1 := Finset.card_union_le (face 0 n ∪ face 0 (-n) ∪ face 1 n ∪ face 1 (-n) ∪ face 2 n) (face 2 (-n))
        have u2 := Finset.card_union_le (face 0 n ∪ face 0 (-n) ∪ face 1 n ∪ face 1 (-n)) (face 2 n)
        have u3 := Finset.card_union_le (face 0 n ∪ face 0 (-n) ∪ face 1 n) (face 1 (-n))
        have u4 := Finset.card_union_le (face 0 n ∪ face 0 (-n)) (face 1 n)
        have u5 := Finset.card_union_le (face 0 n) (face 0 (-n))
        linarith
    _ ≤ 6 * (2 * n + 1) ^ 2 := by
        have c1 := h_face_card 0 n
        have c2 := h_face_card 0 (-n)
        have c3 := h_face_card 1 n
        have c4 := h_face_card 1 (-n)
        have c5 := h_face_card 2 n
        have c6 := h_face_card 2 (-n)
        linarith

/-- Оценка суммы по одной кубической оболочке n ≥ 1: ∑_{k ∈ shell n} |k|⁻⁴ ≤ 54 / n² -/
lemma shell_sum_bound (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ latticeShell n, epsteinTerm k) ≤ 54 * (1 / (n : ℝ) ^ 2) := by
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have h_term_le : ∀ k ∈ latticeShell n, epsteinTerm k ≤ 1 / (n : ℝ) ^ 4 := by
    intro k hk
    have h_rad : shellRadius k = n := (mem_latticeShell_iff n k).mp hk
    have hk_ne : k ≠ 0 := by
      intro h0
      have : shellRadius k = 0 := (shellRadius_eq_zero_iff k).mpr h0
      omega
    unfold epsteinTerm
    rw [if_neg hk_ne]
    have h_sq : (n : ℝ) ^ 2 ≤ latticeNormSq k := by
      rw [← h_rad]; exact latticeNormSq_ge_shell_sq k
    have h_pow4 : (n : ℝ) ^ 4 ≤ (latticeNormSq k) ^ 2 := by
      have : ((n : ℝ) ^ 2) ^ 2 ≤ (latticeNormSq k) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h_sq 2
      linarith [show ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 by ring]
    exact one_div_le_one_div_of_le (pow_pos hn_real_pos 4) h_pow4
  calc
    ∑ k ∈ latticeShell n, epsteinTerm k
      ≤ ∑ _k ∈ latticeShell n, (1 / (n : ℝ) ^ 4) := Finset.sum_le_sum h_term_le
    _ = ((latticeShell n).card : ℝ) * (1 / (n : ℝ) ^ 4) := by simp
    _ ≤ (6 * (2 * (n : ℝ) + 1) ^ 2) * (1 / (n : ℝ) ^ 4) := by
        have h_card_real : ((latticeShell n).card : ℝ) ≤ 6 * (2 * (n : ℝ) + 1) ^ 2 := by
          exact_mod_cast card_latticeShell_le n
        exact mul_le_mul_of_nonneg_right h_card_real (by positivity)
    _ ≤ (54 * (n : ℝ) ^ 2) * (1 / (n : ℝ) ^ 4) := by
        have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
        have h_poly : 6 * (2 * (n : ℝ) + 1) ^ 2 ≤ 54 * (n : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right h_poly (by positivity)
    _ = 54 * (1 / (n : ℝ) ^ 2) := by
        field_simp


/-- ГЛАВНАЯ ТЕОРЕМА ЗАДАЧИ 1:
    Сходимость 3D-ряда Эпштейна ∑_{k ∈ ℤ³ \ {0}} |k|⁻⁴ < ∞ -/
theorem summable_epsteinTerm : Summable epsteinTerm := by
  have h_maj_summable : Summable (fun n : ℕ => 54 * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left 54
  refine summable_of_sum_le (c := ∑' n : ℕ, 54 * (1 / (n : ℝ) ^ 2)) epsteinTerm_nonneg ?_
  intro u
  let N := u.sup shellRadius
  have h_u_sub : u ⊆ insert 0 ((Finset.Icc 1 N).biUnion latticeShell) := by
    intro k hk
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc, hk0, false_or]
      refine ⟨shellRadius k, ⟨?_, Finset.le_sup hk⟩, (mem_latticeShell_iff _ k).mpr rfl⟩
      have h_ne0 : shellRadius k ≠ 0 := fun h0 => hk0 ((shellRadius_eq_zero_iff k).mp h0)
      omega
  have h_disj : ∀ n ∈ Finset.Icc 1 N, ∀ m ∈ Finset.Icc 1 N, n ≠ m →
      Disjoint (latticeShell n) (latticeShell m) := by
    intro n _ m _ hnm
    rw [Finset.disjoint_left]
    intro k hkn hkm
    rw [mem_latticeShell_iff] at hkn hkm
    exact hnm (hkn.symm.trans hkm)
  calc
    ∑ k ∈ u, epsteinTerm k
      ≤ ∑ k ∈ insert 0 ((Finset.Icc 1 N).biUnion latticeShell), epsteinTerm k :=
        Finset.sum_le_sum_of_subset_of_nonneg h_u_sub (fun k _ _ => epsteinTerm_nonneg k)
    _ ≤ epsteinTerm 0 + ∑ k ∈ (Finset.Icc 1 N).biUnion latticeShell, epsteinTerm k := by
        by_cases h0 : (0 : Lattice3) ∈ (Finset.Icc 1 N).biUnion latticeShell
        · rw [Finset.insert_eq_of_mem h0]
          linarith [epsteinTerm_nonneg 0]
        · rw [Finset.sum_insert h0]
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ latticeShell n, epsteinTerm k := by
        simp [epsteinTerm, Finset.sum_biUnion h_disj]
    _ ≤ ∑ n ∈ Finset.Icc 1 N, 54 * (1 / (n : ℝ) ^ 2) :=
        Finset.sum_le_sum (fun n hn => shell_sum_bound n (Finset.mem_Icc.mp hn).1)
    _ ≤ ∑' n : ℕ, 54 * (1 / (n : ℝ) ^ 2) :=
        h_maj_summable.sum_le_tsum (Finset.Icc 1 N) (fun n _ => by positivity)

/-- Вспомогательная лемма: 6 осевых узлов первой оболочки `(±1, 0, 0)`, `(0, ±1, 0)`, `(0, 0, ±1)`
    лежат в `latticeShell 1` и каждый даёт вклад `epsteinTerm = 1`. -/
lemma shell_one_ge_six :
    (6 : ℝ) ≤ ∑ j ∈ latticeShell 1, epsteinTerm j := by
  let e0p : Lattice3 := ![1, 0, 0]
  let e0m : Lattice3 := ![-1, 0, 0]
  let e1p : Lattice3 := ![0, 1, 0]
  let e1m : Lattice3 := ![0, -1, 0]
  let e2p : Lattice3 := ![0, 0, 1]
  let e2m : Lattice3 := ![0, 0, -1]
  let axes : Finset Lattice3 := {e0p, e0m, e1p, e1m, e2p, e2m}
  have h_sub : axes ⊆ latticeShell 1 := by
    intro j hj
    rw [mem_latticeShell_iff]
    simp only [axes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [e0p, e0m, e1p, e1m, e2p, e2m, shellRadius]
  have h_val : ∀ j ∈ axes, (1 : ℝ) = epsteinTerm j := by
    intro j hj
    simp only [axes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      unfold epsteinTerm
      rw [if_neg (by intro h; have := congr_fun h 0; have := congr_fun h 1; have := congr_fun h 2; simp [e0p, e0m, e1p, e1m, e2p, e2m] at *)]
      simp [e0p, e0m, e1p, e1m, e2p, e2m, latticeNormSq]
  have h_card : axes.card = 6 := by
    dsimp [axes, e0p, e0m, e1p, e1m, e2p, e2m]
    decide
  calc
    (6 : ℝ) = ∑ _j ∈ axes, (1 : ℝ) := by simp [h_card]
    _ = ∑ j ∈ axes, epsteinTerm j := Finset.sum_congr rfl h_val
    _ ≤ ∑ j ∈ latticeShell 1, epsteinTerm j :=
        Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun j _ _ => epsteinTerm_nonneg j)

/-- **ТЕОРЕМА О ПОЛОЖИТЕЛЬНОЙ НИЖНЕЙ ГРАНИЦЕ РЯДА ЭПШТЕЙНА:**
    Для любого числа оболочек `N ≥ 1` частичная сумма 3D дзета-ряда Эпштейна
    строго ограничена снизу положительной константой `c = 6 > 0`
    (и, следовательно, полная сумма `Z_3(2) = ∑' k, epsteinTerm k ≥ 6 > 0`). -/
theorem epsteinTerm_pos_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      c ≤ ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ latticeShell k, epsteinTerm j := by
  refine ⟨6, by norm_num, fun N hN => ?_⟩
  have h1_mem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  calc
    (6 : ℝ) ≤ ∑ j ∈ latticeShell 1, epsteinTerm j := shell_one_ge_six
    _ ≤ ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ latticeShell k, epsteinTerm j :=
        Finset.single_le_sum
          (fun k _ => Finset.sum_nonneg (fun j _ => epsteinTerm_nonneg j)) h1_mem

end NavierStokesEpsteinZeta

#print axioms NavierStokesEpsteinZeta.summable_epsteinTerm
#eval IO.println "✅ ЗАДАЧА 1 ЗАВЕРШЕНА: Сходимость 3D-ряда Эпштейна ∑ |k|⁻⁴ < ∞ доказана без sorry!"
