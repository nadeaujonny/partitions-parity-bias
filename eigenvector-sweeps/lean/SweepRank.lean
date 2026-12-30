import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Eigenvector sweeps on simple graphs with few small eigenvalues

`sweep_rank`: let `G` be a connected simple graph with `n` vertices. If all threshold cuts of all
nonconstant functions of an eigenbasis of the normalized Laplacian have conductance at least `h`,
then `h ^ 3 ≤ 1.8 * 10 ^ 10 * n ^ 2 * r * φ ^ 3` for the conductance `φ` of every cut, where `r` is
the number of nonzero eigenvalues that are at most `16 φ`.
`single`: for one eigenfunction `f` with eigenvalue `lam`, `∑ d |f| ≤ 5462 n lam / h ^ (3 / 2)`.
`block`: the lower bound for the energy; this is where it is used that the graph is simple.

This is inequality (2) of `eigenvector-sweeps.pdf`. The proof here does not use medians, and the
blocks do not depend on the function. The proof and the code were written with Claude (Anthropic).
-/

open Finset

noncomputable section
namespace SweepRank

/-- A finite set with nonnegative weights has a weighted median. -/
lemma exists_median (B : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ l, 0 ≤ g l) (hB : B.Nonempty) :
    ∃ l ∈ B, (∑ j ∈ B, g j) / 2 ≤ ∑ j ∈ B with j ≤ l, g j ∧
      (∑ j ∈ B, g j) / 2 ≤ ∑ j ∈ B with l ≤ j, g j := by
  have hT : 0 ≤ ∑ j ∈ B, g j := sum_nonneg fun j _ => hg j
  set D := B.filter fun l => (∑ j ∈ B, g j) / 2 ≤ ∑ j ∈ B with j ≤ l, g j with hD
  have hne : D.Nonempty := by
    refine ⟨B.max' hB, mem_filter.2 ⟨B.max'_mem hB, ?_⟩⟩
    rw [filter_true_of_mem fun j hj => B.le_max' j hj]; linarith
  have hm := mem_filter.1 (D.min'_mem hne)
  refine ⟨D.min' hne, hm.1, hm.2, ?_⟩
  have hsplit : ∑ j ∈ B, g j = ∑ j ∈ B with D.min' hne ≤ j, g j
      + ∑ j ∈ B with ¬ D.min' hne ≤ j, g j := (sum_filter_add_sum_filter_not _ _ _).symm
  have hlow : ∑ j ∈ B with ¬ D.min' hne ≤ j, g j ≤ (∑ j ∈ B, g j) / 2 := by
    rcases (B.filter fun j => ¬ D.min' hne ≤ j).eq_empty_or_nonempty with he | hne'
    · rw [he, sum_empty]; linarith
    · set x := (B.filter fun j => ¬ D.min' hne ≤ j).max' hne' with hx
      have hxm := mem_filter.1 ((B.filter fun j => ¬ D.min' hne ≤ j).max'_mem hne')
      by_contra hcon
      rw [not_le] at hcon
      have hxD : x ∈ D := by
        refine mem_filter.2 ⟨hxm.1, hcon.le.trans ?_⟩
        refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hg j
        exact mem_filter.2 ⟨(mem_filter.1 hj).1, le_max' _ j hj⟩
      exact hxm.2 (D.min'_le x hxD)
  linarith

/-- One block of at most `m` consecutive positions. -/
lemma one_block (n p m : ℕ) (a : ℕ → ℕ → ℝ) (ha0 : ∀ u v, 0 ≤ a u v) (ha1 : ∀ u v, a u v ≤ 1)
    (g : ℕ → ℝ) (hg : ∀ l, 0 ≤ g l) (B : Finset ℕ) (hB : ∀ l ∈ B, p ≤ l ∧ l < p + m)
    (b : ℝ) (hb : 0 < b) (hm : (m : ℝ) ≤ b + 1)
    (hc : ∀ l ∈ B, b ^ 2 ≤ ∑ u ∈ range (l + 1), ∑ v ∈ Ico (l + 1) n, a u v) :
    3 * b ^ 2 * (∑ l ∈ B, g l) ^ 2 ≤
      16 * ∑ u ∈ range n, ∑ v ∈ range n, a u v * (∑ l ∈ B with u ≤ l ∧ l < v, g l) ^ 2 := by
  have hR : 0 ≤ ∑ u ∈ range n, ∑ v ∈ range n, a u v * (∑ l ∈ B with u ≤ l ∧ l < v, g l) ^ 2 :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (ha0 u v) (sq_nonneg _)
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨l, hl, h1, h2⟩ := exists_median B g hg hne
  set Γ := ∑ j ∈ B, g j with hΓ
  have hΓ0 : 0 ≤ Γ := sum_nonneg fun j _ => hg j
  obtain ⟨hpl, hlm⟩ := hB l hl
  have hln : l + 1 ≤ n := by
    by_contra hcon
    have := hc l hl
    rw [Ico_eq_empty (by omega)] at this
    simp only [sum_empty, sum_const_zero] at this
    nlinarith [pow_pos hb 2]
  -- every crossing edge is short or gains half of the weight
  have key : ∀ u ∈ range (l + 1), ∀ v ∈ Ico (l + 1) n,
      (a u v - (if p < u ∧ v < p + m then 1 else 0)) * (Γ ^ 2 / 4) ≤
        a u v * (∑ j ∈ B with u ≤ j ∧ j < v, g j) ^ 2 := by
    intro u hu v hv
    rw [mem_range] at hu; rw [mem_Ico] at hv
    split_ifs with hs
    · have : (a u v - 1) * (Γ ^ 2 / 4) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [ha1 u v]) (by positivity)
      exact this.trans (mul_nonneg (ha0 u v) (sq_nonneg _))
    · rw [sub_zero]
      refine mul_le_mul_of_nonneg_left ?_ (ha0 u v)
      have : Γ / 2 ≤ ∑ j ∈ B with u ≤ j ∧ j < v, g j := by
        by_cases hup : u ≤ p
        · refine h1.trans (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hg j)
          rw [mem_filter] at hj ⊢
          have := hB j hj.1
          exact ⟨hj.1, by omega, by omega⟩
        · refine h2.trans (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hg j)
          rw [mem_filter] at hj ⊢
          have := hB j hj.1
          exact ⟨hj.1, by omega, by omega⟩
      nlinarith
  have hshort : ∑ u ∈ range (l + 1), ∑ v ∈ Ico (l + 1) n,
      (if p < u ∧ v < p + m then (1 : ℝ) else 0) ≤ b ^ 2 / 4 := by
    have e : ∀ u ∈ range (l + 1), ∑ v ∈ Ico (l + 1) n, (if p < u ∧ v < p + m then (1 : ℝ) else 0)
        ≤ (if p < u then (1 : ℝ) else 0) * ((p + m - (l + 1) : ℕ) : ℝ) := by
      intro u _
      by_cases h : p < u
      · simp only [h, true_and, if_true, one_mul]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have : (Ico (l + 1) n).filter (fun v => v < p + m) ⊆ Ico (l + 1) (p + m) := by
          intro v hv; rw [mem_filter, mem_Ico] at hv; rw [mem_Ico]; omega
        exact_mod_cast (card_le_card this).trans (by simp)
      · simp [h]
    refine (sum_le_sum e).trans ?_
    rw [← sum_mul, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have c1 : ((range (l + 1)).filter fun u => p < u).card ≤ l - p := by
      have : (range (l + 1)).filter (fun u => p < u) ⊆ Ico (p + 1) (l + 1) := by
        intro v hv; rw [mem_filter, mem_range] at hv; rw [mem_Ico]; omega
      exact (card_le_card this).trans (by simp)
    have c1' : (((range (l + 1)).filter fun u => p < u).card : ℝ) ≤ (l : ℝ) - p := by
      have : (((range (l + 1)).filter fun u => p < u).card : ℝ) ≤ ((l - p : ℕ) : ℝ) := by
        exact_mod_cast c1
      rwa [Nat.cast_sub hpl] at this
    have c2 : ((p + m - (l + 1) : ℕ) : ℝ) = (p : ℝ) + m - (l + 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [c2]
    have x0 : (0 : ℝ) ≤ (l : ℝ) - p := by
      have : (p : ℝ) ≤ l := by exact_mod_cast hpl
      linarith
    have y0 : (0 : ℝ) ≤ (p : ℝ) + m - (l + 1) := by
      have : ((l + 1 : ℕ) : ℝ) ≤ ((p + m : ℕ) : ℝ) := by exact_mod_cast hlm
      push_cast at this; linarith
    refine (mul_le_mul_of_nonneg_right c1' y0).trans ?_
    nlinarith [sq_nonneg (((l : ℝ) - p) - ((p : ℝ) + m - (l + 1)))]
  have hsub : ∑ u ∈ range (l + 1), ∑ v ∈ Ico (l + 1) n,
        a u v * (∑ j ∈ B with u ≤ j ∧ j < v, g j) ^ 2 ≤
      ∑ u ∈ range n, ∑ v ∈ range n, a u v * (∑ j ∈ B with u ≤ j ∧ j < v, g j) ^ 2 := by
    refine (sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ =>
      mul_nonneg (ha0 u v) (sq_nonneg _)).trans
      (sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => sum_nonneg fun v _ =>
        mul_nonneg (ha0 u v) (sq_nonneg _))
    · intro v hv; rw [mem_Ico] at hv; exact mem_range.2 hv.2
    · intro v hv; rw [mem_range] at hv ⊢; omega
  have hsum := (sum_le_sum fun u hu => sum_le_sum fun v hv => key u hu v hv).trans hsub
  have : ∑ u ∈ range (l + 1), ∑ v ∈ Ico (l + 1) n,
      (a u v - (if p < u ∧ v < p + m then 1 else 0)) * (Γ ^ 2 / 4) =
      (∑ u ∈ range (l + 1), ∑ v ∈ Ico (l + 1) n, a u v - ∑ u ∈ range (l + 1),
        ∑ v ∈ Ico (l + 1) n, (if p < u ∧ v < p + m then (1 : ℝ) else 0)) * (Γ ^ 2 / 4) := by
    rw [← sum_sub_distrib, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_sub_distrib, sum_mul]
  rw [this] at hsum
  have h3 := hc l hl
  have : (3 * b ^ 2 / 4) * (Γ ^ 2 / 4) ≤ (∑ u ∈ range (l + 1), ∑ v ∈ Ico (l + 1) n, a u v -
      ∑ u ∈ range (l + 1), ∑ v ∈ Ico (l + 1) n,
        (if p < u ∧ v < p + m then (1 : ℝ) else 0)) * (Γ ^ 2 / 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- **Block lemma.** If every position in `J` is crossed by at least `b ^ 2` edges of a simple graph
on `n` ordered vertices, then the energy of a function with the increments `g` on `J` is at least
`(3 / 32) (b ^ 3 / n) (∑ g) ^ 2`. -/
lemma block (n : ℕ) (a : ℕ → ℕ → ℝ) (ha0 : ∀ u v, 0 ≤ a u v) (ha1 : ∀ u v, a u v ≤ 1)
    (g : ℕ → ℝ) (hg : ∀ l, 0 ≤ g l) (J : Finset ℕ) (b : ℝ) (hb : 0 < b)
    (hc : ∀ l ∈ J, b ^ 2 ≤ ∑ u ∈ range (l + 1), ∑ v ∈ Ico (l + 1) n, a u v) :
    3 * b ^ 3 * (∑ l ∈ J, g l) ^ 2 ≤
      32 * n * ∑ u ∈ range n, ∑ v ∈ range n, a u v * (∑ l ∈ J with u ≤ l ∧ l < v, g l) ^ 2 := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨l0, hl0⟩
  · simp
  have hJn : ∀ l ∈ J, l < n := by
    intro l hl
    by_contra hcon
    have := hc l hl
    rw [Ico_eq_empty (by omega)] at this
    simp only [sum_empty, sum_const_zero] at this
    nlinarith [pow_pos hb 2]
  have hbn : b ≤ n := by
    have h1 := hc l0 hl0
    have h2 : ∑ u ∈ range (l0 + 1), ∑ v ∈ Ico (l0 + 1) n, a u v ≤ (n : ℝ) * n := by
      calc _ ≤ ∑ u ∈ range n, ∑ v ∈ range n, (1 : ℝ) := by
            refine (sum_le_sum fun u _ => (sum_le_sum fun v _ => ha1 u v).trans
              (sum_le_sum_of_subset_of_nonneg (t := range n) ?_ fun _ _ _ => zero_le_one)).trans
              (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sum_nonneg fun _ _ => zero_le_one)
            · intro v hv; rw [mem_Ico] at hv; exact mem_range.2 hv.2
            · intro v hv; rw [mem_range] at hv ⊢; have := hJn l0 hl0; omega
        _ = _ := by simp
    exact abs_le_of_sq_le_sq' (by nlinarith) (Nat.cast_nonneg n) |>.2
  set m := ⌈b⌉₊ with hm
  have hm0 : 0 < m := Nat.ceil_pos.2 hb
  have hm1 : (m : ℝ) ≤ b + 1 := (Nat.ceil_lt_add_one hb.le).le
  have hbm : b ≤ m := Nat.le_ceil b
  set K := n / m + 1 with hK
  have hKb : (K : ℝ) * b ≤ 2 * n := by
    have : ((n / m : ℕ) : ℝ) * m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
    have h0 : (0 : ℝ) ≤ ((n / m : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hK]; push_cast; nlinarith
  have hmap : ∀ l ∈ J, l / m ∈ range K := fun l hl =>
    mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (hJn l hl).le))
  have hfib : ∀ (P : ℕ → Prop) [DecidablePred P], ∑ l ∈ J with P l, g l =
      ∑ j ∈ range K, ∑ l ∈ (J.filter fun l => l / m = j) with P l, g l := by
    intro P _
    rw [← sum_fiberwise_of_maps_to (s := J.filter P) (t := range K) (g := fun l => l / m)
      (fun l hl => hmap l (mem_filter.1 hl).1)]
    refine sum_congr rfl fun j _ => sum_congr ?_ fun _ _ => rfl
    ext l; simp only [mem_filter]; tauto
  have hblk : ∀ j ∈ range K, 3 * b ^ 2 * (∑ l ∈ J with l / m = j, g l) ^ 2 ≤
      16 * ∑ u ∈ range n, ∑ v ∈ range n,
        a u v * (∑ l ∈ (J.filter fun l => l / m = j) with u ≤ l ∧ l < v, g l) ^ 2 := by
    intro j _
    refine one_block n (j * m) m a ha0 ha1 g hg _ (fun l hl => ?_) b hb hm1
      fun l hl => hc l (mem_filter.1 hl).1
    have h := (mem_filter.1 hl).2
    subst h
    exact ⟨Nat.div_mul_le_self l m, by
      have := Nat.div_add_mod l m; have := Nat.mod_lt l hm0; rw [Nat.mul_comm]; omega⟩
  have hall := sum_le_sum hblk
  rw [← mul_sum, ← mul_sum] at hall
  have hE : ∑ j ∈ range K, ∑ u ∈ range n, ∑ v ∈ range n,
        a u v * (∑ l ∈ (J.filter fun l => l / m = j) with u ≤ l ∧ l < v, g l) ^ 2 ≤
      ∑ u ∈ range n, ∑ v ∈ range n, a u v * (∑ l ∈ J with u ≤ l ∧ l < v, g l) ^ 2 := by
    rw [sum_comm]
    refine sum_le_sum fun u _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun v _ => ?_
    rw [← mul_sum, hfib fun l => u ≤ l ∧ l < v]
    exact mul_le_mul_of_nonneg_left
      (sum_sq_le_sq_sum_of_nonneg fun j _ => sum_nonneg fun l _ => hg l) (ha0 u v)
  have hcs : (∑ l ∈ J, g l) ^ 2 ≤ K * ∑ j ∈ range K, (∑ l ∈ J with l / m = j, g l) ^ 2 := by
    have h1 : ∑ l ∈ J, g l = ∑ j ∈ range K, ∑ l ∈ J with l / m = j, g l :=
      (sum_fiberwise_of_maps_to hmap g).symm
    rw [h1]
    simpa using sq_sum_le_card_mul_sum_sq (s := range K) (f := fun j => ∑ l ∈ J with l / m = j, g l)
  set E := ∑ u ∈ range n, ∑ v ∈ range n, a u v * (∑ l ∈ J with u ≤ l ∧ l < v, g l) ^ 2
  set Q := ∑ j ∈ range K, (∑ l ∈ J with l / m = j, g l) ^ 2
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have h16 : 3 * b ^ 2 * Q ≤ 16 * E := by linarith
  calc 3 * b ^ 3 * (∑ l ∈ J, g l) ^ 2 ≤ 3 * b ^ 3 * (K * Q) := by gcongr
    _ = (K * b) * (3 * b ^ 2 * Q) := by ring
    _ ≤ (2 * n) * (3 * b ^ 2 * Q) := by gcongr
    _ ≤ (2 * n) * (16 * E) := by gcongr
    _ = _ := by ring

/-! ## One eigenfunction, with the vertices numbered such that it is monotone -/

/-- increments of a function, as a sum over positions -/
lemma incr (F : ℕ → ℝ) (n u v : ℕ) (_hu : u < n) (hv : v < n) (huv : u ≤ v) :
    ∑ l ∈ range (n - 1), (if u ≤ l ∧ l < v then F (l + 1) - F l else 0) = F v - F u := by
  rw [← sum_filter]
  have : (range (n - 1)).filter (fun l => u ≤ l ∧ l < v) = Ico u v := by
    ext l; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, sum_Ico_sub F huv]

/-- double sum over pairs, position by position -/
lemma pair_sum (n : ℕ) (d g : ℕ → ℝ) :
    ∑ v ∈ range n, ∑ u ∈ range n, d v * d u * ∑ l ∈ range (n - 1),
        ((if u ≤ l ∧ l < v then g l else 0) + (if v ≤ l ∧ l < u then g l else 0)) =
      ∑ l ∈ range (n - 1), 2 * g l * ((∑ u ∈ range (l + 1), d u) * ∑ v ∈ Ico (l + 1) n, d v) := by
  have h1 : ∀ l ∈ range (n - 1), ∑ v ∈ range n, ∑ u ∈ range n,
      d v * d u * (if u ≤ l ∧ l < v then g l else 0) =
      g l * ((∑ u ∈ range (l + 1), d u) * ∑ v ∈ Ico (l + 1) n, d v) := by
    intro l hl
    rw [mem_range] at hl
    have e1 : range (l + 1) = (range n).filter fun u => u ≤ l := by
      ext u; simp only [mem_filter, mem_range]; omega
    have e2 : Ico (l + 1) n = (range n).filter fun v => l < v := by
      ext u; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [e1, e2, sum_filter, sum_filter, sum_mul_sum, mul_sum, sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases hu : u ≤ l <;> by_cases hv : l < v <;> simp [hu, hv]; ring
  have h2 : ∀ l ∈ range (n - 1), ∑ v ∈ range n, ∑ u ∈ range n,
      d v * d u * (if v ≤ l ∧ l < u then g l else 0) =
      g l * ((∑ u ∈ range (l + 1), d u) * ∑ v ∈ Ico (l + 1) n, d v) := by
    intro l hl
    rw [← h1 l hl, sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  calc _ = ∑ v ∈ range n, ∑ u ∈ range n, ∑ l ∈ range (n - 1),
        (d v * d u * (if u ≤ l ∧ l < v then g l else 0) +
          d v * d u * (if v ≤ l ∧ l < u then g l else 0)) := by
        refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    _ = ∑ l ∈ range (n - 1), ∑ v ∈ range n, ∑ u ∈ range n,
        (d v * d u * (if u ≤ l ∧ l < v then g l else 0) +
          d v * d u * (if v ≤ l ∧ l < u then g l else 0)) := by
        rw [sum_comm' (t' := range n) (s' := fun _ => range n) (by simp)]
        rw [sum_congr rfl fun v _ => sum_comm, sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [sum_comm]
    _ = _ := by
        refine sum_congr rfl fun l hl => ?_
        simp only [sum_add_distrib]
        rw [h1 l hl, h2 l hl]; ring

/-- dyadic levels -/
lemma dyadic (X w : ℝ) (hX : 0 < X) (K : ℕ) (h1 : X ≤ w) (h2 : w < 4 ^ K * X) :
    w ≤ ∑ k ∈ range K, (if 4 ^ k * X ≤ w then 4 ^ (k + 1) * X else 0) := by
  induction K with
  | zero => simp at h2; linarith
  | succ K ih =>
    rw [sum_range_succ]
    by_cases h : w < 4 ^ K * X
    · have : (0 : ℝ) ≤ if 4 ^ K * X ≤ w then 4 ^ (K + 1) * X else 0 := by split_ifs <;> positivity
      linarith [ih h]
    · rw [if_pos (not_lt.1 h)]
      have : (0 : ℝ) ≤ ∑ k ∈ range K, (if 4 ^ k * X ≤ w then 4 ^ (k + 1) * X else 0) :=
        sum_nonneg fun k _ => by split_ifs <;> positivity
      linarith

section
variable (n : ℕ) (a : ℕ → ℕ → ℝ) (ha0 : ∀ u v, 0 ≤ a u v) (ha1 : ∀ u v, a u v ≤ 1)
  (hs : ∀ u v, a u v = a v u) (F : ℕ → ℝ) (hF : Monotone F) (d : ℕ → ℝ) (hd : ∀ v, 0 ≤ d v)
  (lam η : ℝ) (hlam : 0 ≤ lam) (hη : 0 < η)
  (ev : ∀ v ∈ range n, ∑ u ∈ range n, a v u * (F v - F u) = lam * d v * F v)
include ha0 hs hF hd hlam ev

/-- energy of the part of `F` that belongs to the positions in `J` -/
lemma energy_le (J : Finset ℕ) (hJ : J ⊆ range (n - 1)) :
    ∑ u ∈ range n, ∑ v ∈ range n, a u v *
        (∑ l ∈ J with u ≤ l ∧ l < v, (F (l + 1) - F l)) ^ 2 ≤
      lam * (∑ l ∈ J, (F (l + 1) - F l)) * ∑ v ∈ range n, d v * |F v| := by
  have hg : ∀ l, 0 ≤ F (l + 1) - F l := fun l => sub_nonneg.2 (hF l.le_succ)
  set S : ℕ → ℕ → ℝ := fun u v => ∑ l ∈ J with u ≤ l ∧ l < v, (F (l + 1) - F l) with hS
  set ρ : ℕ → ℝ := fun v => ∑ l ∈ J with l < v, (F (l + 1) - F l) with hρ
  have hS0 : ∀ u v, 0 ≤ S u v := fun u v => sum_nonneg fun l _ => hg l
  have hSz : ∀ u v, v ≤ u → S u v = 0 := by
    intro u v h
    simp only [hS]
    rw [filter_false_of_mem fun l _ => by omega, sum_empty]
  have hSρ : ∀ u v, u ≤ v → S u v = ρ v - ρ u := by
    intro u v h
    have : ρ v = ρ u + S u v := by
      simp only [hS, hρ]
      rw [← sum_union]
      · refine sum_congr ?_ fun _ _ => rfl
        ext l; simp only [mem_union, mem_filter]
        constructor
        · rintro ⟨h1, h2⟩; by_cases h3 : l < u
          · exact Or.inl ⟨h1, h3⟩
          · exact Or.inr ⟨h1, by omega, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
          · exact ⟨h1, by omega⟩
          · exact ⟨h1, h3⟩
      · rw [disjoint_left]; intro l h1 h2
        rw [mem_filter] at h1 h2; omega
    linarith
  have hSF : ∀ u ∈ range n, ∀ v ∈ range n, u ≤ v → S u v ≤ F v - F u := by
    intro u hu v hv h
    rw [← incr F n u v (mem_range.1 hu) (mem_range.1 hv) h, ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => hg l
    rw [mem_filter] at hl ⊢; exact ⟨hJ hl.1, hl.2⟩
  have hterm : ∀ u ∈ range n, ∀ v ∈ range n,
      S u v ^ 2 + S v u ^ 2 ≤ (ρ v - ρ u) * (F v - F u) := by
    intro u hu v hv
    rcases le_total u v with h | h
    · rw [hSz v u h, ← hSρ u v h]
      nlinarith [hS0 u v, hSF u hu v hv h]
    · rw [hSz u v h]
      have := hSρ v u h
      have e : (ρ v - ρ u) * (F v - F u) = S v u * (F u - F v) := by rw [this]; ring
      rw [e]; nlinarith [hS0 v u, hSF v hv u hu h]
  have hsw : ∑ u ∈ range n, ∑ v ∈ range n, a u v * S v u ^ 2 =
      ∑ u ∈ range n, ∑ v ∈ range n, a u v * S u v ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hs]
  have h2 : 2 * ∑ u ∈ range n, ∑ v ∈ range n, a u v * S u v ^ 2 ≤
      ∑ u ∈ range n, ∑ v ∈ range n, a u v * ((ρ v - ρ u) * (F v - F u)) := by
    rw [two_mul]; nth_rw 2 [← hsw]
    rw [← sum_add_distrib]
    refine sum_le_sum fun u hu => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hterm u hu v hv) (ha0 u v)
  have h3 : ∑ u ∈ range n, ∑ v ∈ range n, a u v * ((ρ v - ρ u) * (F v - F u)) =
      2 * ∑ v ∈ range n, ρ v * (lam * d v * F v) := by
    have e1 : ∑ v ∈ range n, ρ v * (lam * d v * F v) =
        ∑ v ∈ range n, ∑ u ∈ range n, a v u * (ρ v * (F v - F u)) := by
      refine sum_congr rfl fun v hv => ?_
      rw [← ev v hv, mul_sum]; exact sum_congr rfl fun u _ => by ring
    have e2 : ∑ v ∈ range n, ∑ u ∈ range n, a v u * (ρ v * (F v - F u)) =
        ∑ u ∈ range n, ∑ v ∈ range n, a u v * (ρ v * (F v - F u)) := by
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hs]
    rw [e1, two_mul]
    nth_rw 1 [e2]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  have h4 : ∑ v ∈ range n, ρ v * (lam * d v * F v) ≤
      lam * (∑ l ∈ J, (F (l + 1) - F l)) * ∑ v ∈ range n, d v * |F v| := by
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    have r0 : 0 ≤ ρ v := sum_nonneg fun l _ => hg l
    have r1 : ρ v ≤ ∑ l ∈ J, (F (l + 1) - F l) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun l _ _ => hg l
    have hdF : 0 ≤ d v * |F v| := mul_nonneg (hd v) (abs_nonneg _)
    calc ρ v * (lam * d v * F v) ≤ ρ v * (lam * d v * |F v|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hlam (hd v))) r0
      _ = lam * ρ v * (d v * |F v|) := by ring
      _ ≤ _ := by gcongr
  linarith
end

/-- **An eigenfunction without good threshold cuts is concentrated on a small volume.** -/
theorem single (n : ℕ) (a : ℕ → ℕ → ℝ) (ha0 : ∀ u v, 0 ≤ a u v) (ha1 : ∀ u v, a u v ≤ 1)
    (hs : ∀ u v, a u v = a v u) (F : ℕ → ℝ) (hF : Monotone F) (d : ℕ → ℝ) (hd : ∀ v, 0 ≤ d v)
    (lam η : ℝ) (hlam : 0 ≤ lam) (hη : 0 < η)
    (ev : ∀ v ∈ range n, ∑ u ∈ range n, a v u * (F v - F u) = lam * d v * F v)
    (mean : ∑ v ∈ range n, d v * F v = 0) (norm : ∑ v ∈ range n, d v * F v ^ 2 = 1)
    (cut : ∀ l, l + 1 < n → F l < F (l + 1) →
      η ^ 2 * min (∑ u ∈ range (l + 1), d u) (∑ v ∈ Ico (l + 1) n, d v) ≤
        ∑ u ∈ range (l + 1), ∑ v ∈ Ico (l + 1) n, a u v) :
    η ^ 3 * ∑ v ∈ range n, d v * |F v| ≤ 5462 * n * lam := by
  set g : ℕ → ℝ := fun l => F (l + 1) - F l with hgdef
  have hg : ∀ l, 0 ≤ g l := fun l => sub_nonneg.2 (hF l.le_succ)
  set W : ℕ → ℝ := fun l => ∑ u ∈ range (l + 1), d u with hW
  set W' : ℕ → ℝ := fun l => ∑ v ∈ Ico (l + 1) n, d v with hW'
  set w : ℕ → ℝ := fun l => min (W l) (W' l) with hw
  set M := ∑ v ∈ range n, d v with hM
  set N := ∑ v ∈ range n, d v * |F v| with hN
  have hW0 : ∀ l, 0 ≤ W l := fun l => sum_nonneg fun u _ => hd u
  have hW0' : ∀ l, 0 ≤ W' l := fun l => sum_nonneg fun u _ => hd u
  have hw0 : ∀ l, 0 ≤ w l := fun l => le_min (hW0 l) (hW0' l)
  have hWM : ∀ l ∈ range (n - 1), W l + W' l = M := by
    intro l hl; rw [mem_range] at hl
    simp only [hW, hW', hM, range_eq_Ico]
    exact sum_Ico_consecutive d (Nat.zero_le _) (by omega)
  have hM0 : 0 ≤ M := sum_nonneg fun u _ => hd u
  have hMpos : 0 < M := by
    rcases hM0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hz := (sum_eq_zero_iff_of_nonneg fun u _ => hd u).1 h.symm
      rw [sum_eq_zero fun v hv => by rw [hz v hv, zero_mul]] at norm
      norm_num at norm
  have hN0 : 0 ≤ N := sum_nonneg fun v _ => mul_nonneg (hd v) (abs_nonneg _)
  have habs : ∀ v ∈ range n, ∀ u ∈ range n, |F v - F u| = ∑ l ∈ range (n - 1),
      ((if u ≤ l ∧ l < v then g l else 0) + (if v ≤ l ∧ l < u then g l else 0)) := by
    intro v hv u hu
    rw [sum_add_distrib]
    rw [mem_range] at hv hu
    rcases le_total u v with h | h
    · rw [incr F n u v hu hv h, abs_of_nonneg (sub_nonneg.2 (hF h))]
      rw [sum_eq_zero fun l _ => if_neg (by omega), add_zero]
    · rw [incr F n v u hv hu h, abs_of_nonpos (sub_nonpos.2 (hF h))]
      rw [sum_eq_zero fun l _ => if_neg (by omega), zero_add, neg_sub]
  -- step A
  have hA : N ≤ 2 * ∑ l ∈ range (n - 1), w l * g l := by
    have h1 : M * N ≤ ∑ v ∈ range n, ∑ u ∈ range n, d v * d u * |F v - F u| := by
      rw [hN, mul_sum]
      refine sum_le_sum fun v _ => ?_
      have : M * F v = ∑ u ∈ range n, d u * (F v - F u) := by
        simp only [mul_sub, sum_sub_distrib]; rw [mean, sub_zero, ← sum_mul]
      calc M * (d v * |F v|) = d v * |M * F v| := by rw [abs_mul, abs_of_nonneg hM0]; ring
        _ ≤ d v * ∑ u ∈ range n, |d u * (F v - F u)| := by
            rw [this]; exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hd v)
        _ = _ := by
            rw [mul_sum]; refine sum_congr rfl fun u _ => ?_
            rw [abs_mul, abs_of_nonneg (hd u)]; ring
    have h2 : ∑ v ∈ range n, ∑ u ∈ range n, d v * d u * |F v - F u| =
        ∑ l ∈ range (n - 1), 2 * g l * (W l * W' l) := by
      rw [← pair_sum]
      exact sum_congr rfl fun v hv => sum_congr rfl fun u hu => by rw [habs v hv u hu]
    have h3 : ∑ l ∈ range (n - 1), 2 * g l * (W l * W' l) ≤
        M * (2 * ∑ l ∈ range (n - 1), w l * g l) := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun l hl => ?_
      have : W l * W' l ≤ M * w l := by
        rw [← min_mul_max (W l) (W' l), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (hw0 l)
        rw [← hWM l hl]
        exact max_le (by linarith [hW0' l]) (by linarith [hW0 l])
      nlinarith [hg l]
    exact le_of_mul_le_mul_left (by linarith) hMpos
  -- step B
  have hB : ∀ s : ℝ, 0 < s → ∑ l ∈ range (n - 1), (if w l < s ^ 2 then w l * g l else 0) ≤ 4 * s := by
    intro s hs0
    set gt : ℕ → ℝ := fun l => if w l < s ^ 2 then g l else 0 with hgt
    set Z : Finset ℕ := (range n).filter fun u => W u < s ^ 2 with hZ
    set Z' : Finset ℕ := (range n).filter fun v => ∑ x ∈ Ico v n, d x < s ^ 2 with hZ'
    have vZ : ∑ u ∈ Z, d u ≤ s ^ 2 := by
      rcases Z.eq_empty_or_nonempty with h | h
      · rw [h, sum_empty]; positivity
      · have hm := (mem_filter.1 (Z.max'_mem h)).2
        refine le_trans ?_ hm.le
        exact sum_le_sum_of_subset_of_nonneg
          (fun x hx => mem_range.2 (Nat.lt_succ_of_le (Z.le_max' x hx))) fun x _ _ => hd x
    have vZ' : ∑ u ∈ Z', d u ≤ s ^ 2 := by
      rcases Z'.eq_empty_or_nonempty with h | h
      · rw [h, sum_empty]; positivity
      · have hm := (mem_filter.1 (Z'.min'_mem h)).2
        refine le_trans ?_ hm.le
        exact sum_le_sum_of_subset_of_nonneg
          (fun x hx => mem_Ico.2 ⟨Z'.min'_le x hx, mem_range.1 (mem_filter.1 hx).1⟩)
          fun x _ _ => hd x
    set ι : ℕ → ℝ := fun u => if u ∈ Z ∪ Z' then 1 else 0 with hι
    have hι0 : ∀ u, 0 ≤ ι u := fun u => by simp only [hι]; split_ifs <;> norm_num
    have vι : ∑ u ∈ range n, d u * ι u ≤ 2 * s ^ 2 := by
      have e : ∑ u ∈ range n, d u * ι u = ∑ u ∈ Z ∪ Z', d u := by
        simp only [hι, mul_ite, mul_one, mul_zero]
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext x; simp only [mem_filter, mem_union, hZ, hZ']; tauto
      have := sum_union_inter (s₁ := Z) (s₂ := Z') (f := d)
      have h0 : 0 ≤ ∑ u ∈ Z ∩ Z', d u := sum_nonneg fun u _ => hd u
      linarith
    -- the tail part of an increment
    have ht : ∀ v ∈ range n, ∀ u ∈ range n, ∑ l ∈ range (n - 1),
        ((if u ≤ l ∧ l < v then gt l else 0) + (if v ≤ l ∧ l < u then gt l else 0)) ≤
        (ι u + ι v) * |F v - F u| := by
      intro v hv u hu
      by_cases hex : ∃ l ∈ range (n - 1), w l < s ^ 2 ∧ ((u ≤ l ∧ l < v) ∨ (v ≤ l ∧ l < u))
      · obtain ⟨l, hl, hwl, hc⟩ := hex
        have one : 1 ≤ ι u + ι v := by
          have aux : ∀ x ∈ range n, ∀ y ∈ range n, x ≤ l → l < y → 1 ≤ ι x + ι y := by
            intro x hx y hy hxl hly
            rcases min_lt_iff.1 hwl with h | h
            · have : x ∈ Z := mem_filter.2 ⟨hx, lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg
                (range_subset_range.2 (by omega)) fun z _ _ => hd z) h⟩
              have h1 : 1 ≤ ι x := by simp only [hι]; rw [if_pos (mem_union_left _ this)]
              linarith [hι0 y]
            · have : y ∈ Z' := mem_filter.2 ⟨hy, lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg
                (Ico_subset_Ico_left (by omega)) fun z _ _ => hd z) h⟩
              have h1 : 1 ≤ ι y := by simp only [hι]; rw [if_pos (mem_union_right _ this)]
              linarith [hι0 x]
          rcases hc with h | h
          · exact aux u hu v hv h.1 h.2
          · rw [add_comm]; exact aux v hv u hu h.1 h.2
        calc _ ≤ |F v - F u| := by
              rw [habs v hv u hu]
              refine sum_le_sum fun l _ => ?_
              have : gt l ≤ g l := by simp only [hgt]; split_ifs; exacts [le_rfl, hg l]
              split_ifs <;> linarith
          _ ≤ _ := le_mul_of_one_le_left (abs_nonneg _) one
      · push Not at hex
        rw [sum_eq_zero]
        · exact mul_nonneg (add_nonneg (hι0 u) (hι0 v)) (abs_nonneg _)
        · intro l hl
          by_cases hwl : w l < s ^ 2
          · have := hex l hl hwl
            rw [if_neg (by omega), if_neg (by omega), add_zero]
          · simp only [hgt, if_neg hwl]; simp
    have h1 : M * ∑ l ∈ range (n - 1), (if w l < s ^ 2 then w l * g l else 0) ≤
        ∑ l ∈ range (n - 1), 2 * gt l * (W l * W' l) := by
      rw [mul_sum]
      refine sum_le_sum fun l hl => ?_
      simp only [hgt]
      split_ifs
      · have : M * w l ≤ 2 * (W l * W' l) := by
          rw [← min_mul_max (W l) (W' l), ← hWM l hl]
          have := le_max_left (W l) (W' l); have := le_max_right (W l) (W' l)
          nlinarith [hw0 l]
        nlinarith [hg l]
      · simp
    rw [← pair_sum] at h1
    have hsq : ∑ v ∈ range n, ∑ u ∈ range n, d v * d u * (F v - F u) ^ 2 = 2 * M := by
      have : ∀ v ∈ range n, ∑ u ∈ range n, d v * d u * (F v - F u) ^ 2 =
          d v * F v ^ 2 * M - 2 * (d v * F v) * (∑ u ∈ range n, d u * F u)
            + d v * ∑ u ∈ range n, d u * F u ^ 2 := by
        intro v _
        rw [hM, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun u _ => by ring
      rw [sum_congr rfl this, mean, norm]
      simp only [mul_zero, sub_zero, mul_one, sum_add_distrib]
      rw [← sum_mul, norm]; ring
    have h2 : ∑ v ∈ range n, ∑ u ∈ range n, d v * d u * ∑ l ∈ range (n - 1),
        ((if u ≤ l ∧ l < v then gt l else 0) + (if v ≤ l ∧ l < u then gt l else 0)) ≤
        ∑ v ∈ range n, ∑ u ∈ range n, d v * d u *
          ((ι u + ι v) / (2 * s) + s * (F v - F u) ^ 2) := by
      refine sum_le_sum fun v hv => sum_le_sum fun u hu => ?_
      refine mul_le_mul_of_nonneg_left ((ht v hv u hu).trans ?_) (mul_nonneg (hd v) (hd u))
      have e : (F v - F u) ^ 2 = |F v - F u| ^ 2 := (sq_abs _).symm
      rw [e]
      set t := |F v - F u| with htt
      have aux : ∀ x, ι x * t ≤ ι x / (2 * s) + s / 2 * t ^ 2 := by
        intro x
        have h0 : 0 ≤ (1 - s * t) ^ 2 / (2 * s) := by positivity
        have h1 : (1 - s * t) ^ 2 / (2 * s) = 1 / (2 * s) + s / 2 * t ^ 2 - t := by
          field_simp; ring
        simp only [hι]; split_ifs
        · linarith
        · have : 0 ≤ s / 2 * t ^ 2 := by positivity
          simpa using this
      have := aux u; have := aux v
      rw [add_mul, add_div]; linarith
    have h3 : ∑ v ∈ range n, ∑ u ∈ range n, d v * d u *
          ((ι u + ι v) / (2 * s) + s * (F v - F u) ^ 2) =
        (∑ u ∈ range n, d u * ι u) * M / s +
          s * ∑ v ∈ range n, ∑ u ∈ range n, d v * d u * (F v - F u) ^ 2 := by
      have e : ∀ v ∈ range n, ∑ u ∈ range n, d v * d u *
          ((ι u + ι v) / (2 * s) + s * (F v - F u) ^ 2) =
          d v * ((∑ u ∈ range n, d u * ι u) / (2 * s)) + d v * ι v * (M / (2 * s)) +
          s * ∑ u ∈ range n, d v * d u * (F v - F u) ^ 2 := by
        intro v _
        rw [hM, sum_div, sum_div, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun u _ => by ring
      rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← hM]
      ring
    rw [h3, hsq] at h2
    have h4 : (∑ u ∈ range n, d u * ι u) * M / s ≤ 2 * s * M := by
      rw [div_le_iff₀ hs0]; nlinarith
    exact le_of_mul_le_mul_left (by linarith) hMpos
  -- step C
  have hC : ∀ r : ℝ, 0 < r →
      3 * (η * r) ^ 3 * ∑ l ∈ range (n - 1), (if r ^ 2 ≤ w l then g l else 0) ≤
        32 * n * (lam * N) := by
    intro r hr
    set J := (range (n - 1)).filter fun l => r ^ 2 ≤ w l ∧ F l < F (l + 1) with hJ
    have e : ∑ l ∈ range (n - 1), (if r ^ 2 ≤ w l then g l else 0) = ∑ l ∈ J, g l := by
      rw [hJ, sum_filter]
      refine sum_congr rfl fun l _ => ?_
      by_cases h1 : r ^ 2 ≤ w l
      · rcases (hF l.le_succ).lt_or_eq with h2 | h2
        · rw [if_pos h1, if_pos ⟨h1, h2⟩]
        · have h2' : F l = F (l + 1) := h2
          rw [if_pos h1, if_neg fun h => h.2.ne h2']; simp [hgdef, h2']
      · rw [if_neg h1, if_neg fun h => h1 h.1]
    rw [e]
    have hb := block n a ha0 ha1 g hg J (η * r) (by positivity) (by
      intro l hl
      rw [hJ, mem_filter, mem_range] at hl
      refine le_trans ?_ (cut l (by omega) hl.2.2)
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hl.2.1 (by positivity))
    have he := energy_le n a ha0 hs F hF d hd lam hlam ev J (filter_subset _ _)
    set A := ∑ l ∈ J, g l with hAdef
    have hA0 : 0 ≤ A := sum_nonneg fun l _ => hg l
    rcases hA0.lt_or_eq with h | h
    · refine le_of_mul_le_mul_right ?_ h
      calc 3 * (η * r) ^ 3 * A * A = 3 * (η * r) ^ 3 * A ^ 2 := by ring
        _ ≤ 32 * n * (lam * A * N) := hb.trans (mul_le_mul_of_nonneg_left he (by positivity))
        _ = _ := by ring
    · rw [← h, mul_zero]; positivity
  -- step D
  rcases hN0.lt_or_eq with hNpos | h0
  swap
  · rw [← h0, mul_zero]; positivity
  set s := N / 16 with hsdef
  have hs0 : 0 < s := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ l ∈ range (n - 1), w l < 4 ^ K * s ^ 2 := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (M / s ^ 2) (by norm_num : (1 : ℝ) < 4)
    refine ⟨K, fun l hl => ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hK
    refine lt_of_le_of_lt ((min_le_left _ _).trans ?_) hK
    rw [← hWM l hl]; linarith [hW0' l]
  have hsplit : ∑ l ∈ range (n - 1), w l * g l ≤
      ∑ l ∈ range (n - 1), (if w l < s ^ 2 then w l * g l else 0) +
      ∑ k ∈ range K, 4 ^ (k + 1) * s ^ 2 *
        ∑ l ∈ range (n - 1), (if (2 ^ k * s) ^ 2 ≤ w l then g l else 0) := by
    have e : ∑ k ∈ range K, 4 ^ (k + 1) * s ^ 2 *
        ∑ l ∈ range (n - 1), (if (2 ^ k * s) ^ 2 ≤ w l then g l else 0) =
        ∑ l ∈ range (n - 1), (∑ k ∈ range K,
          (if 4 ^ k * s ^ 2 ≤ w l then 4 ^ (k + 1) * s ^ 2 else 0)) * g l := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
      have : (2 ^ k * s) ^ 2 = 4 ^ k * s ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      rw [this]; split_ifs <;> ring
    rw [e, ← sum_add_distrib]
    refine sum_le_sum fun l hl => ?_
    have hpos : 0 ≤ (∑ k ∈ range K,
        (if 4 ^ k * s ^ 2 ≤ w l then 4 ^ (k + 1) * s ^ 2 else 0)) * g l :=
      mul_nonneg (sum_nonneg fun k _ => by split_ifs <;> positivity) (hg l)
    split_ifs with h
    · linarith
    · rw [zero_add]
      exact mul_le_mul_of_nonneg_right
        (dyadic (s ^ 2) (w l) (by positivity) K (not_lt.1 h) (hK l hl)) (hg l)
  have hlev : ∀ k ∈ range K, η ^ 3 * s * (4 ^ (k + 1) * s ^ 2 *
        ∑ l ∈ range (n - 1), (if (2 ^ k * s) ^ 2 ≤ w l then g l else 0)) ≤
      128 / 3 * n * (lam * N) * (1 / 2) ^ k := by
    intro k _
    have := hC (2 ^ k * s) (by positivity)
    set A := ∑ l ∈ range (n - 1), (if (2 ^ k * s) ^ 2 ≤ w l then g l else 0)
    have h8 : (4 : ℝ) ^ (k + 1) = 4 * (2 ^ k) ^ 3 * (1 / 2) ^ k := by
      have h1 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
      have h2 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      rw [pow_succ, h2]; linear_combination (-4 * ((2 : ℝ) ^ k) ^ 2) * h1
    calc η ^ 3 * s * (4 ^ (k + 1) * s ^ 2 * A)
        = 4 / 3 * (1 / 2) ^ k * (3 * (η * (2 ^ k * s)) ^ 3 * A) := by rw [h8]; ring
      _ ≤ 4 / 3 * (1 / 2) ^ k * (32 * n * (lam * N)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hgeo : ∑ k ∈ range K, ((1 : ℝ) / 2) ^ k ≤ 2 := by
    have : ∀ K : ℕ, ∑ k ∈ range K, ((1 : ℝ) / 2) ^ k = 2 - 2 * (1 / 2) ^ K := by
      intro K
      induction K with
      | zero => simp
      | succ K ih => rw [sum_range_succ, ih, pow_succ]; ring
    rw [this]; have : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
    linarith
  have hlevs := sum_le_sum hlev
  rw [← mul_sum, ← mul_sum] at hlevs
  have hlevs' := hlevs.trans (mul_le_mul_of_nonneg_left hgeo (by positivity))
  set D := ∑ k ∈ range K, 4 ^ (k + 1) * s ^ 2 *
        ∑ l ∈ range (n - 1), (if (2 ^ k * s) ^ 2 ≤ w l then g l else 0)
  have hBs := hB s hs0
  have hND : N ≤ 4 * D := by
    have : 4 * s = N / 4 := by rw [hsdef]; ring
    linarith
  have hfin : η ^ 3 * D ≤ 4096 / 3 * n * lam := by
    refine le_of_mul_le_mul_right ?_ hs0
    have : N = 16 * s := by rw [hsdef]; ring
    calc η ^ 3 * D * s = η ^ 3 * s * D := by ring
      _ ≤ 128 / 3 * n * (lam * N) * 2 := hlevs'
      _ = _ := by rw [this]; ring
  have hη3 : 0 < η ^ 3 := by positivity
  have hnl : 0 ≤ (n : ℝ) * lam := by positivity
  calc η ^ 3 * N ≤ η ^ 3 * (4 * D) := by gcongr
    _ ≤ 5462 * n * lam := by linarith

/-! ## The theorem for graphs -/

section graph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- the volume of a set of vertices -/
def vol (S : Finset V) : ℝ := ∑ v ∈ S, (G.degree v : ℝ)

/-- the number of edges between `S` and its complement -/
def cut (S : Finset V) : ℝ := ∑ u ∈ S, ∑ v ∈ Sᶜ, if G.Adj u v then 1 else 0

/-- `f i`, `i : V`, is an orthonormal basis of eigenfunctions of the random walk Laplacian with
the eigenvalues `lam i`. Equivalently, the vectors `v ↦ √(deg v) * f i v` are an orthonormal
eigenbasis of the normalized Laplacian. -/
structure IsEigenbasis (f : V → V → ℝ) (lam : V → ℝ) : Prop where
  orth : ∀ i j, ∑ v, (G.degree v : ℝ) * f i v * f j v = if i = j then 1 else 0
  eig : ∀ i v, ∑ u, (if G.Adj v u then f i v - f i u else 0) = lam i * G.degree v * f i v

/-- every nontrivial threshold cut of `f` has conductance at least `h` -/
def SweepAtLeast (f : V → ℝ) (h : ℝ) : Prop :=
  ∀ t, (univ.filter fun v => f v ≤ t).Nonempty → (univ.filter fun v => f v ≤ t)ᶜ.Nonempty →
    h * min (vol G (univ.filter fun v => f v ≤ t)) (vol G (univ.filter fun v => f v ≤ t)ᶜ) ≤
      cut G (univ.filter fun v => f v ≤ t)

lemma single_graph [Nonempty V] (f : V → ℝ) (lam η : ℝ) (hlam : 0 ≤ lam) (hη : 0 < η)
    (ev : ∀ v, ∑ u, (if G.Adj v u then f v - f u else 0) = lam * G.degree v * f v)
    (mean : ∑ v, (G.degree v : ℝ) * f v = 0) (norm : ∑ v, (G.degree v : ℝ) * f v ^ 2 = 1)
    (hsw : SweepAtLeast G f (η ^ 2)) :
    η ^ 3 * ∑ v, (G.degree v : ℝ) * |f v| ≤ 5462 * Fintype.card V * lam := by
  set n := Fintype.card V with hn
  have hn0 : 0 < n := Fintype.card_pos
  set e0 : Fin n ≃ V := (Fintype.equivFin V).symm
  set e : Fin n ≃ V := (Tuple.sort (f ∘ e0)).trans e0 with he
  have hmono : Monotone (f ∘ e) := Tuple.monotone_sort (f ∘ e0)
  set p : ℕ → V := fun k => e ⟨min k (n - 1), by omega⟩ with hp
  have hpk : ∀ k (hk : k < n), p k = e ⟨k, hk⟩ := by
    intro k hk; simp only [hp]; congr 2; omega
  have hFm : Monotone (f ∘ p) := fun x y hxy => hmono (by
    simp only [Fin.mk_le_mk]; omega)
  have hsum : ∀ ψ : V → ℝ, ∑ k ∈ range n, ψ (p k) = ∑ x, ψ x := by
    intro ψ
    rw [← e.sum_comp ψ, sum_range]
    exact sum_congr rfl fun k _ => by rw [hpk k k.2]
  have hidx : ∀ x, p (e.symm x) = x := fun x => by rw [hpk _ (e.symm x).2]; simp
  have hdeg : ∀ v, (G.degree v : ℝ) = ∑ u, if G.Adj v u then (1 : ℝ) else 0 := by
    intro v
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← G.card_neighborFinset_eq_degree,
      G.neighborFinset_eq_filter]
  have key := single n (fun u v => if G.Adj (p u) (p v) then 1 else 0)
    (fun u v => by split_ifs <;> norm_num)
    (fun u v => by split_ifs <;> norm_num)
    (fun u v => by simp only [G.adj_comm]) (f ∘ p) hFm (fun k => (G.degree (p k) : ℝ))
    (fun k => Nat.cast_nonneg _) lam η hlam hη
    (by
      intro v _
      change _ = lam * (G.degree (p v) : ℝ) * f (p v)
      rw [← ev (p v), ← hsum fun u => if G.Adj (p v) u then f (p v) - f u else 0]
      refine sum_congr rfl fun u _ => ?_
      simp only [Function.comp]; split_ifs <;> ring)
    (by rw [← mean, ← hsum fun x => (G.degree x : ℝ) * f x]; rfl)
    (by rw [← norm, ← hsum fun x => (G.degree x : ℝ) * f x ^ 2]; rfl)
    (by
      intro l hl hlt
      set T := univ.filter fun v => f v ≤ f (p l) with hT
      have hmem : ∀ k, k < n → (p k ∈ T ↔ k ≤ l) := by
        intro k hk
        rw [hT, mem_filter]
        constructor
        · rintro ⟨_, h⟩
          by_contra hcon
          have : (f ∘ p) (l + 1) ≤ (f ∘ p) k := hFm (by omega)
          simp only [Function.comp] at this hlt
          linarith
        · intro h; exact ⟨mem_univ _, hFm h⟩
      have hr : ∀ ψ : V → ℝ, ∑ u ∈ range (l + 1), ψ (p u) = ∑ x ∈ T, ψ x := by
        intro ψ
        have h1 : range (l + 1) = (range n).filter fun k => p k ∈ T := by
          ext k; simp only [mem_filter, mem_range]
          constructor
          · intro h; exact ⟨by omega, (hmem k (by omega)).2 (by omega)⟩
          · rintro ⟨h, h'⟩; have := (hmem k h).1 h'; omega
        rw [h1, sum_filter, hsum fun x => if x ∈ T then ψ x else 0, ← sum_filter]
        exact sum_congr (by ext x; simp) fun _ _ => rfl
      have hr' : ∀ ψ : V → ℝ, ∑ u ∈ Ico (l + 1) n, ψ (p u) = ∑ x ∈ Tᶜ, ψ x := by
        intro ψ
        have h1 : Ico (l + 1) n = (range n).filter fun k => p k ∈ Tᶜ := by
          ext k; simp only [mem_filter, mem_range, mem_Ico, mem_compl]
          constructor
          · rintro ⟨h, h'⟩; exact ⟨h', fun hc => by have := (hmem k h').1 hc; omega⟩
          · rintro ⟨h, h'⟩
            refine ⟨?_, h⟩
            by_contra hcon; exact h' ((hmem k h).2 (by omega))
        rw [h1, sum_filter, hsum fun x => if x ∈ Tᶜ then ψ x else 0, ← sum_filter]
        exact sum_congr (by ext x; simp) fun _ _ => rfl
      have := hsw (f (p l)) ⟨p l, (hmem l (by omega)).2 le_rfl⟩
        ⟨p (l + 1), mem_compl.2 fun h => by have := (hmem (l + 1) hl).1 h; omega⟩
      rw [hr fun x => (G.degree x : ℝ), hr' fun x => (G.degree x : ℝ),
        hr fun x => ∑ v ∈ Ico (l + 1) n, if G.Adj x (p v) then (1 : ℝ) else 0]
      refine this.trans (le_of_eq ?_)
      unfold cut
      exact sum_congr rfl fun u _ => (hr' fun y => if G.Adj u y then (1 : ℝ) else 0).symm)
  rw [← hsum fun x => (G.degree x : ℝ) * |f x|]
  exact key

omit [DecidableEq V] in
/-- summation by parts -/
lemma energy_symm (g k : V → ℝ) :
    ∑ v, k v * ∑ u, (if G.Adj v u then g v - g u else 0) =
      (∑ v, ∑ u, if G.Adj v u then (k v - k u) * (g v - g u) else 0) / 2 := by
  have h1 : ∑ v, k v * ∑ u, (if G.Adj v u then g v - g u else 0) =
      ∑ v, ∑ u, if G.Adj v u then k v * (g v - g u) else 0 := by
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun u _ => by split_ifs <;> simp
  have h2 : ∑ v, ∑ u, (if G.Adj v u then k v * (g v - g u) else 0) =
      ∑ v, ∑ u, if G.Adj v u then k u * (g u - g v) else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp only [G.adj_comm]
  rw [h1, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_two]
  nth_rw 2 [h2]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun u _ => by split_ifs <;> ring

lemma final_arith (h φ s n k : ℝ) (hh : 0 ≤ h) (hφ : 0 ≤ φ) (hk : 0 ≤ k) (h1 : 1 ≤ φ * s)
    (hsum : h ^ 3 * (7 / 16 * s) ≤ k * (87392 * n * φ) ^ 2) :
    h ^ 3 ≤ 18000000000 * n ^ 2 * k * φ ^ 3 := by
  have h2 : h ^ 3 * (7 / 16) ≤ k * (87392 * n * φ) ^ 2 * φ := by
    calc h ^ 3 * (7 / 16) ≤ h ^ 3 * (7 / 16) * (φ * s) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = h ^ 3 * (7 / 16 * s) * φ := by ring
      _ ≤ _ := by gcongr
  have h3 : 0 ≤ k * n ^ 2 * φ ^ 3 := by positivity
  nlinarith [h2, h3]

set_option maxHeartbeats 1000000 in
/-- **Eigenvector sweeps when there are few small eigenvalues.** Let `G` be a connected simple graph
with `n` vertices, `f i` an orthonormal eigenbasis, and suppose that all threshold cuts of all
eigenfunctions with nonzero eigenvalue have conductance at least `h`. Let `S` be any set with at
most half of the volume, `φ` its conductance, and `r` the number of eigenvalues in `(0, 16 φ]`.
Then `h ^ 3 ≤ 1.8 * 10 ^ 10 * n ^ 2 * r * φ ^ 3`, that is, `h ≤ C (n ^ 2 r) ^ (1 / 3) φ`. -/
theorem sweep_rank (hG : G.Connected) (f : V → V → ℝ) (lam : V → ℝ) (hf : IsEigenbasis G f lam)
    (h : ℝ) (hh : 0 < h) (hsw : ∀ i, lam i ≠ 0 → SweepAtLeast G (f i) h)
    (S : Finset V) (hS : 0 < vol G S) (hS2 : 2 * vol G S ≤ vol G univ) :
    h ^ 3 ≤ 18000000000 * (Fintype.card V : ℝ) ^ 2 *
      ((univ.filter fun i => 0 < lam i ∧ lam i ≤ 16 * (cut G S / vol G S)).card : ℝ) *
      (cut G S / vol G S) ^ 3 := by
  have : Nonempty V := hG.nonempty
  set s := vol G S with hs
  set M := vol G univ with hM
  set φ := cut G S / s with hφ
  set d : V → ℝ := fun v => G.degree v with hd
  have hd0 : ∀ v, 0 ≤ d v := fun v => Nat.cast_nonneg _
  have hMpos : 0 < M := by linarith
  -- all degrees are positive
  have hnt : Nontrivial V := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    have : S = univ := by
      obtain ⟨x, hx⟩ : S.Nonempty := by
        rw [nonempty_iff_ne_empty]; rintro rfl; simp [hs, vol] at hS
      ext y; simp [Subsingleton.elim y x, hx]
    rw [hs, this, ← hM] at hS2; linarith
  have hdpos : ∀ v, 0 < d v := fun v => by
    have := hG.preconnected.degree_pos_of_nontrivial v
    simp only [hd]; exact_mod_cast this
  -- the eigenvalues are nonnegative, and the eigenvalue 0 has only constant eigenfunctions
  have hlamE : ∀ i, lam i = (∑ v, ∑ u, if G.Adj v u then (f i v - f i u) * (f i v - f i u) else 0) / 2 := by
    intro i
    rw [← energy_symm]
    have h1 := hf.orth i i
    rw [if_pos rfl] at h1
    calc lam i = lam i * ∑ v, (G.degree v : ℝ) * f i v * f i v := by rw [h1, mul_one]
      _ = _ := by
        rw [mul_sum]; refine sum_congr rfl fun v _ => ?_
        rw [hf.eig]; ring
  have hterm0 : ∀ i v u, 0 ≤ if G.Adj v u then (f i v - f i u) * (f i v - f i u) else 0 :=
    fun i v u => by split_ifs; exacts [mul_self_nonneg _, le_rfl]
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => by
    rw [hlamE]
    exact div_nonneg (sum_nonneg fun v _ => sum_nonneg fun u _ => hterm0 i v u) (by norm_num)
  have hconst : ∀ i, lam i = 0 → ∀ u v, f i u = f i v := by
    intro i hi
    have h0 := hlamE i
    rw [hi, eq_comm, div_eq_zero_iff] at h0
    have h0 := h0.resolve_right (by norm_num)
    rw [sum_eq_zero_iff_of_nonneg fun v _ => sum_nonneg fun u _ => hterm0 i v u] at h0
    have hadj : ∀ u v, G.Adj u v → f i u = f i v := by
      intro u v huv
      have h1 := (sum_eq_zero_iff_of_nonneg fun x _ => hterm0 i u x).1 (h0 u (mem_univ _)) v (mem_univ _)
      rw [if_pos huv] at h1
      have := mul_self_eq_zero.1 h1; linarith
    intro u v
    obtain ⟨w⟩ := hG.preconnected u v
    induction w with
    | nil => rfl
    | cons hab _ ih => exact (hadj _ _ hab).trans ih
  -- the test function
  set g : V → ℝ := fun v => (if v ∈ S then 1 else 0) - s / M with hg
  have hsM : s / M ≤ 1 / 2 := by rw [div_le_div_iff₀ hMpos (by norm_num)]; linarith
  have hsM0 : 0 ≤ s / M := by positivity
  have hg1 : ∀ v, |g v| ≤ 1 := fun v => by
    simp only [hg]; rw [abs_le]; split_ifs <;> constructor <;> linarith
  have hSsum : ∑ v, d v * (if v ∈ S then 1 else 0) = s := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, hs, vol]; exact sum_congr (by ext; simp) fun _ _ => rfl
  have hMsum : ∑ v, d v = M := rfl
  have hgmean : ∑ v, d v * g v = 0 := by
    simp only [hg, mul_sub, sum_sub_distrib]
    rw [hSsum, ← sum_mul, hMsum]; field_simp; ring
  have hgnorm : s / 2 ≤ ∑ v, d v * g v * g v := by
    have : ∑ v, d v * g v * g v = ∑ v, d v * g v * (if v ∈ S then 1 else 0) := by
      have e : ∑ v, d v * g v * g v = ∑ v, d v * g v * (if v ∈ S then 1 else 0)
          - (∑ v, d v * g v) * (s / M) := by
        rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun v _ => by simp only [hg]; ring
      rw [e, hgmean, zero_mul, sub_zero]
    rw [this]
    have e : ∑ v, d v * g v * (if v ∈ S then 1 else 0) = s - s * (s / M) := by
      have e' : ∀ v, d v * g v * (if v ∈ S then 1 else 0) =
          d v * (if v ∈ S then 1 else 0) - d v * (if v ∈ S then 1 else 0) * (s / M) := by
        intro v; simp only [hg]; split_ifs <;> ring
      simp only [e']
      rw [sum_sub_distrib, ← sum_mul, hSsum]
    rw [e]; nlinarith
  -- expansion in the eigenbasis
  set c : V → ℝ := fun i => ∑ v, d v * g v * f i v with hc
  have hexp : ∀ v, ∑ i, c i * f i v = g v := by
    set A : Matrix V V ℝ := Matrix.of fun i v => √(d v) * f i v with hA
    have hAA : A * A.transpose = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, ← hf.orth i j]
      refine sum_congr rfl fun v _ => ?_
      simp only [hA, Matrix.transpose_apply, Matrix.of_apply]
      linear_combination (f i v * f j v) * Real.mul_self_sqrt (hd0 v)
    have hAA' : A.transpose * A = 1 := mul_eq_one_comm.1 hAA
    have hcomp : ∀ u v, ∑ i, √(d u) * f i u * (√(d v) * f i v) = if u = v then 1 else 0 := by
      intro u v
      have := congrFun (congrFun hAA' u) v
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      exact this
    intro v
    have hsv : 0 < √(d v) := Real.sqrt_pos.2 (hdpos v)
    refine mul_right_cancel₀ hsv.ne' ?_
    calc (∑ i, c i * f i v) * √(d v)
        = ∑ u, √(d u) * g u * ∑ i, √(d u) * f i u * (√(d v) * f i v) := by
          simp only [hc, sum_mul, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun u _ => sum_congr rfl fun i _ => ?_
          linear_combination (-(g u * f i u * f i v * √(d v))) * Real.mul_self_sqrt (hd0 u)
      _ = g v * √(d v) := by
          simp only [hcomp, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
          ring
  have hpars : ∑ v, d v * g v * g v = ∑ i, c i ^ 2 := by
    calc _ = ∑ v, d v * g v * ∑ i, c i * f i v := sum_congr rfl fun v _ => by rw [hexp]
      _ = ∑ i, c i * ∑ v, d v * g v * f i v := by
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by ring
      _ = _ := sum_congr rfl fun i _ => by rw [sq]
  have hcut : cut G S = ∑ i, lam i * c i ^ 2 := by
    have h1 : ∑ v, g v * ∑ u, (if G.Adj v u then g v - g u else 0) = ∑ i, lam i * c i ^ 2 := by
      have e : ∀ v, ∑ u, (if G.Adj v u then g v - g u else 0) =
          ∑ i, c i * (lam i * d v * f i v) := by
        intro v
        simp only [hd, ← hf.eig, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        split_ifs
        · rw [← hexp v, ← hexp u, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
        · simp
      simp only [e, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      calc _ = lam i * c i * ∑ v, d v * g v * f i v := by
            rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
        _ = _ := by rw [sq]; simp only [hc]; ring
    rw [← h1, energy_symm, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_two]
    have e1 : cut G S = ∑ v, ∑ u, if G.Adj v u then (if v ∈ S ∧ u ∉ S then (1 : ℝ) else 0) else 0 := by
      unfold cut
      rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
      have z : ∑ v ∈ univ.filter (fun v => ¬ v ∈ S), ∑ u,
          (if G.Adj v u then (if v ∈ S ∧ u ∉ S then (1 : ℝ) else 0) else 0) = 0 := by
        refine sum_eq_zero fun v hv => sum_eq_zero fun u _ => ?_
        rw [mem_filter] at hv; simp [hv.2]
      rw [z, add_zero]
      refine sum_congr (by ext; simp) fun v hv => ?_
      rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
      have hv' : v ∈ S := by simpa using hv
      have z : ∑ u ∈ univ.filter (· ∈ S),
          (if G.Adj v u then (if v ∈ S ∧ u ∉ S then (1 : ℝ) else 0) else 0) = 0 := by
        refine sum_eq_zero fun u hu => ?_
        rw [mem_filter] at hu; simp [hu.2]
      rw [z, zero_add]
      refine sum_congr (by ext; simp) fun u hu => ?_
      have : u ∉ S := by simpa using hu
      simp [hv', this]
    have e2 : cut G S = ∑ v, ∑ u, if G.Adj v u then (if u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) else 0 := by
      rw [e1, sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp only [G.adj_comm]
    nth_rw 1 [e1]; rw [e2, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    simp only [hg]
    by_cases h1 : v ∈ S <;> by_cases h2 : u ∈ S <;> by_cases h3 : G.Adj v u <;>
      simp only [h1, h2, h3, if_true, if_false, not_true, not_false_iff, and_true, and_self,
        and_false] <;> ring
  have hc0 : ∀ i, lam i = 0 → c i = 0 := by
    intro i hi
    obtain ⟨x⟩ := ‹Nonempty V›
    have : c i = (∑ v, d v * g v) * f i x := by
      rw [sum_mul]; exact sum_congr rfl fun v _ => by rw [hconst i hi v x]
    rw [this, hgmean, zero_mul]
  -- the cut has at least one edge
  have hcut1 : 1 ≤ cut G S := by
    have hnat : cut G S = ((∑ u ∈ S, ∑ v ∈ Sᶜ, if G.Adj u v then 1 else 0 : ℕ) : ℝ) := by
      unfold cut; push_cast; rfl
    have hpos : 0 < cut G S := by
      have h0 : 0 ≤ cut G S := by rw [hnat]; exact Nat.cast_nonneg _
      rcases h0.lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        rw [hcut, eq_comm, sum_eq_zero_iff_of_nonneg
          fun i _ => mul_nonneg (hlam0 i) (sq_nonneg _)] at h1
        have : ∑ i, c i ^ 2 = 0 := sum_eq_zero fun i hi => by
          rcases mul_eq_zero.1 (h1 i hi) with h2 | h2
          · rw [hc0 i h2]; norm_num
          · exact h2
        rw [← hpars] at this; linarith
    rw [hnat] at hpos ⊢
    exact_mod_cast hpos
  have hφ0 : 0 < φ := by rw [hφ]; positivity
  have hφs : φ * s = cut G S := by rw [hφ]; field_simp
  set I := univ.filter fun i => 0 < lam i ∧ lam i ≤ 16 * φ with hI
  -- most of the test function is in the span of the low eigenfunctions
  have hlow : 7 / 16 * s ≤ ∑ i ∈ I, c i ^ 2 := by
    have h1 : ∑ i, c i ^ 2 = ∑ i ∈ I, c i ^ 2 + ∑ i ∈ univ.filter (fun i => ¬ (0 < lam i ∧ lam i ≤ 16 * φ)), c i ^ 2 :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    have h2 : 16 * φ * ∑ i ∈ univ.filter (fun i => ¬ (0 < lam i ∧ lam i ≤ 16 * φ)), c i ^ 2 ≤ φ * s := by
      rw [hφs, hcut, mul_sum]
      refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun i _ _ => mul_nonneg (hlam0 i) (sq_nonneg _))
      have hi := (mem_filter.1 hi).2
      rcases (hlam0 i).lt_or_eq with h3 | h3
      · have : 16 * φ < lam i := by by_contra hcon; exact hi ⟨h3, not_lt.1 hcon⟩
        exact mul_le_mul_of_nonneg_right this.le (sq_nonneg _)
      · rw [hc0 i h3.symm]; simp
    have h3 : ∑ i ∈ univ.filter (fun i => ¬ (0 < lam i ∧ lam i ≤ 16 * φ)), c i ^ 2 ≤ s / 16 := by
      refine le_of_mul_le_mul_left ?_ hφ0; linarith
    rw [← hpars] at h1; linarith
  -- each coefficient is small
  set η := √h with hη
  have hη0 : 0 < η := Real.sqrt_pos.2 hh
  have hη2 : η ^ 2 = h := Real.sq_sqrt hh.le
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hcoef : ∀ i ∈ I, h ^ 3 * c i ^ 2 ≤ (87392 * n * φ) ^ 2 := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := (mem_filter.1 hi).2
    have horth : ∑ v, (G.degree v : ℝ) * f i v = 0 := by
      have h1 : lam i * ∑ v, (G.degree v : ℝ) * f i v = 0 := by
        have := energy_symm G (f i) fun _ => 1
        simp only [one_mul, sub_self, zero_mul, ite_self, sum_const_zero, zero_div] at this
        rw [← this, mul_sum]
        exact sum_congr rfl fun v _ => by rw [hf.eig]; ring
      exact (mul_eq_zero.1 h1).resolve_left hi1.ne'
    have h1 := single_graph G (f i) (lam i) η hi1.le hη0 (hf.eig i) horth
      (by have := hf.orth i i; rw [if_pos rfl] at this; rw [← this]
          exact sum_congr rfl fun v _ => by ring)
      (by rw [hη2]; exact hsw i hi1.ne')
    have h2 : |c i| ≤ ∑ v, (G.degree v : ℝ) * |f i v| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (hd0 v)]
      calc d v * |g v| * |f i v| ≤ d v * 1 * |f i v| := by
            have := hg1 v; have := hd0 v; gcongr
        _ = _ := by rw [mul_one]
    have h3 : η ^ 3 * |c i| ≤ 87392 * n * φ := by
      calc η ^ 3 * |c i| ≤ η ^ 3 * ∑ v, (G.degree v : ℝ) * |f i v| := by gcongr
        _ ≤ 5462 * n * lam i := h1
        _ ≤ 5462 * n * (16 * φ) := by gcongr
        _ = _ := by ring
    calc h ^ 3 * c i ^ 2 = (η ^ 3 * |c i|) ^ 2 := by rw [mul_pow, sq_abs, ← hη2]; ring
      _ ≤ _ := by gcongr
  have hsum : h ^ 3 * (7 / 16 * s) ≤ I.card * (87392 * n * φ) ^ 2 := by
    calc _ ≤ h ^ 3 * ∑ i ∈ I, c i ^ 2 := by gcongr
      _ = ∑ i ∈ I, h ^ 3 * c i ^ 2 := mul_sum _ _ _
      _ ≤ ∑ _i ∈ I, (87392 * n * φ) ^ 2 := sum_le_sum hcoef
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  exact final_arith _ _ _ _ _ hh.le hφ0.le (Nat.cast_nonneg _) (by rw [hφs]; exact hcut1) hsum

end graph

end SweepRank
