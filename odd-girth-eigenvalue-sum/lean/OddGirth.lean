import NearSymmetry
import Mathlib.Combinatorics.SimpleGraph.Walks.Operations
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Log

open Finset Matrix

noncomputable section

/-!
# The largest and the smallest eigenvalue of a graph without short odd cycles

`odd_girth_bound`: if a graph with `n` vertices has no closed walk of odd length at most `2 r + 1`
(that is, no odd cycle of such a length), then `(λ₁ + λₙ) r ^ 3 ≤ 10 ^ 9 n`.

`odd_girth_signless`: under the same hypothesis the smallest eigenvalue `q` of the signless Laplacian
satisfies `q r ^ 3 ≤ 10 ^ 6 n`.

The proof and the code were written with Claude (Anthropic).
-/

namespace EigenvaluePairs

open Classical in
/-- the vertices that can be reached from `S` by a walk of length less than `r` -/
def Wl {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Finset V :=
  univ.filter fun x => ∃ y ∈ S, ∃ w : G.Walk y x, w.length < r

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

omit [DecidableEq V] in
lemma mem_Wl {S : Finset V} {r : ℕ} {x : V} :
    x ∈ Wl G S r ↔ ∃ y ∈ S, ∃ w : G.Walk y x, w.length < r := by simp [Wl]

omit [DecidableEq V] in
lemma mem_ball {v : V} {r : ℕ} {x : V} :
    x ∈ Wl G {v} r ↔ ∃ w : G.Walk v x, w.length < r := by simp [Wl]

omit [DecidableEq V] in
lemma Wl_mono (S : Finset V) {r s : ℕ} (h : r ≤ s) : Wl G S r ⊆ Wl G S s := fun x hx => by
  rw [mem_Wl] at hx ⊢
  obtain ⟨y, hy, w, hw⟩ := hx
  exact ⟨y, hy, w, by omega⟩

omit [DecidableEq V] in
lemma Wl_adj {S : Finset V} {r : ℕ} {x y : V} (hx : x ∈ Wl G S r) (h : G.Adj x y) :
    y ∈ Wl G S (r + 1) := by
  rw [mem_Wl] at hx ⊢
  obtain ⟨z, hz, w, hw⟩ := hx
  exact ⟨z, hz, w.concat h, by rw [SimpleGraph.Walk.length_concat]; omega⟩

omit [DecidableEq V] in
lemma sub_Wl (S : Finset V) {r : ℕ} (hr : 0 < r) : S ⊆ Wl G S r := fun x hx =>
  (mem_Wl G).2 ⟨x, hx, SimpleGraph.Walk.nil, by simpa using hr⟩

omit [DecidableEq V] in
lemma Wl_zero (S : Finset V) : Wl G S 0 = ∅ := by
  ext x; simp [mem_Wl]

omit [DecidableEq V] in
lemma Wl_ball {K : Finset V} {v : V} {r h : ℕ} (hK : K ⊆ Wl G {v} (r + 1)) :
    Wl G K (h + 1) ⊆ Wl G {v} (r + h + 1) := fun x hx => by
  obtain ⟨y, hy, w, hw⟩ := (mem_Wl G).1 hx
  obtain ⟨z, hz, w', hw'⟩ := (mem_Wl G).1 (hK hy)
  exact (mem_Wl G).2 ⟨z, hz, w'.append w, by rw [SimpleGraph.Walk.length_append]; omega⟩

omit [DecidableEq V] in
lemma Wl_sep {K K' : Finset V} {h : ℕ} {z : V} (h1 : z ∈ Wl G K (h + 1)) (h2 : z ∈ Wl G K' (h + 1)) :
    ∃ x ∈ K', x ∈ Wl G K (2 * h + 1) := by
  obtain ⟨y, hy, w, hw⟩ := (mem_Wl G).1 h1
  obtain ⟨y', hy', w', hw'⟩ := (mem_Wl G).1 h2
  refine ⟨y', hy', (mem_Wl G).2 ⟨y, hy, w.append w'.reverse, ?_⟩⟩
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega

/-- a ball without short odd closed walks is bipartite -/
lemma exists_sign {r : ℕ} (hG : ∀ (v : V) (w : G.Walk v v), Odd w.length → 2 * r + 1 < w.length)
    (v : V) : ∃ e : V → ℝ, (∀ x, e x * e x = 1) ∧
      ∀ x y, x ∈ Wl G {v} (r + 1) → y ∈ Wl G {v} (r + 1) → G.Adj x y → e x * e y = -1 := by
  classical
  let P : V → Prop := fun x => ∃ w : G.Walk v x, w.length ≤ r ∧ Even w.length
  refine ⟨fun x => if P x then 1 else -1, fun x => by
    by_cases h : P x <;> simp [h], ?_⟩
  intro x y hx hy hxy
  obtain ⟨wx, hwx⟩ := (mem_ball G).1 hx
  obtain ⟨wy, hwy⟩ := (mem_ball G).1 hy
  have key : ∀ (a : G.Walk v x) (b : G.Walk v y), a.length ≤ r → b.length ≤ r →
      ¬(Even a.length ↔ Even b.length) := by
    intro a b ha hb hab
    have h3 := hG v ((a.concat hxy).append b.reverse) (by
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
        SimpleGraph.Walk.length_reverse, Nat.odd_iff]
      rw [Nat.even_iff, Nat.even_iff] at hab; omega)
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
      SimpleGraph.Walk.length_reverse] at h3
    omega
  by_cases p1 : P x <;> by_cases p2 : P y
  · obtain ⟨a, ha, ha'⟩ := p1
    obtain ⟨b, hb, hb'⟩ := p2
    exact absurd (iff_of_true ha' hb') (key a b ha hb)
  · simp [p1, p2]
  · simp [p1, p2]
  · have e1 : ¬Even wx.length := fun h => p1 ⟨wx, by omega, h⟩
    have e2 : ¬Even wy.length := fun h => p2 ⟨wy, by omega, h⟩
    exact absurd (iff_of_false e1 e2) (key wx wy (by omega) (by omega))

/-! ### The test vector for one cluster -/

/-- the mass of a set -/
def ma (p : V → ℝ) (S : Finset V) : ℝ := ∑ v ∈ S, p v ^ 2

omit [Fintype V] [DecidableEq V] in
lemma ma_nonneg (p : V → ℝ) (S : Finset V) : 0 ≤ ma p S := sum_nonneg fun _ _ => sq_nonneg _
omit [Fintype V] [DecidableEq V] in
lemma ma_mono (p : V → ℝ) {S T : Finset V} (h : S ⊆ T) : ma p S ≤ ma p T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

/-- the vertices at distance `j` from `K` -/
def Lv (K : Finset V) (j : ℕ) : Finset V := Wl G K (j + 1) \ Wl G K j

lemma Lv_disj (K : Finset V) {i j : ℕ} (h : i ≠ j) : Disjoint (Lv G K i) (Lv G K j) := by
  wlog hij : i < j generalizing i j
  · exact (this h.symm (by omega)).symm
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact (mem_sdiff.1 hx').2 (Wl_mono G K (by omega) (mem_sdiff.1 hx).1)

/-- few levels have a large share of a total -/
lemma few_large {h : ℕ} (f : ℕ → ℝ) (T : ℝ) (hT : 0 < T)
    (hs : ∑ j ∈ range h, f j ≤ T) (f0 : ∀ j, 0 ≤ f j) :
    (5 : ℝ) * #{j ∈ range h | 5 * T < h * f j} ≤ h := by
  have h1 : ∑ j ∈ range h with 5 * T < h * f j, 5 * T ≤ ∑ j ∈ range h, h * f j :=
    (sum_le_sum fun j hj => (mem_filter.1 hj).2.le).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (f0 j))
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg h))
  nlinarith

section
variable [DecidableRel G.Adj]

lemma test_bound {l b : ℝ} {p : V → ℝ} (p0 : ∀ v, 0 ≤ p v) (hp : G.adjMatrix ℝ *ᵥ p = l • p)
    (hb : ∀ x : V → ℝ, b * (x ⬝ᵥ x) ≤ x ⬝ᵥ G.adjMatrix ℝ *ᵥ x) (hlb : 0 ≤ l + b)
    (K : Finset V) {h : ℕ} (hh : 0 < h) (e : V → ℝ) (e1 : ∀ x, e x * e x = 1)
    (e2 : ∀ x y, x ∈ Wl G K (h + 1) → y ∈ Wl G K (h + 1) → G.Adj x y → e x * e y = -1) :
    (l + b) * ma p K * h ^ 3 ≤ 125 * (#(Wl G K (h + 1)) * ma p (Wl G K (h + 1))) := by
  set U := Wl G K (h + 1) with hU
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have KU : K ⊆ U := sub_Wl G K (by omega)
  rcases (ma_nonneg p K).eq_or_lt with hK | hK
  · rw [← hK]; have := ma_nonneg p U; simp only [mul_zero, zero_mul]; positivity
  have mU : 0 < ma p U := hK.trans_le (ma_mono p KU)
  have cU : (0 : ℝ) < #U := by
    have : U.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne] at mU; simp [ma] at mU
    exact_mod_cast this.card_pos
  -- levels
  have LU : ∀ j, j ≤ h → Lv G K j ⊆ U := fun j hj =>
    sdiff_subset.trans (Wl_mono G K (by omega))
  have tot : ∀ (f : V → ℝ), (∀ v, 0 ≤ f v) → ∀ s : ℕ, s ≤ 1 →
      ∑ j ∈ range h, ∑ v ∈ Lv G K (j + s), f v ≤ ∑ v ∈ U, f v := by
    intro f f0 s hs
    rw [← sum_biUnion]
    · refine sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => f0 v
      intro v hv
      obtain ⟨j, hj, hv⟩ := mem_biUnion.1 hv
      exact LU (j + s) (by have := mem_range.1 hj; omega) hv
    · intro i _ j _ hij
      exact Lv_disj G K (by omega)
  let s : ℕ → ℝ := fun j => #(Lv G K j)
  let m : ℕ → ℝ := fun j => ma p (Lv G K j)
  let P : ℕ → ℝ := fun j => ∑ v ∈ Lv G K j, p v
  have P0 : ∀ j, 0 ≤ P j := fun j => sum_nonneg fun v _ => p0 v
  have Psq : ∀ j, P j ^ 2 ≤ s j * m j := fun j => sq_sum_le_card_mul_sum_sq
  have ts : ∀ t : ℕ, t ≤ 1 → ∑ j ∈ range h, s (j + t) ≤ #U := fun t ht => by
    have := tot (fun _ => 1) (fun _ => zero_le_one) t ht
    simpa [s] using this
  have tm : ∀ t : ℕ, t ≤ 1 → ∑ j ∈ range h, m (j + t) ≤ ma p U := fun t ht =>
    tot (fun v => p v ^ 2) (fun _ => sq_nonneg _) t ht
  have s0 : ∀ j, 0 ≤ s j := fun j => Nat.cast_nonneg _
  have m0 : ∀ j, 0 ≤ m j := fun j => ma_nonneg p _
  have b1 := few_large (h := h) (fun j => s (j + 0)) #U cU (ts 0 (by omega)) fun j => s0 _
  have b2 := few_large (h := h) (fun j => s (j + 1)) #U cU (ts 1 le_rfl) fun j => s0 _
  have b3 := few_large (h := h) (fun j => m (j + 0)) (ma p U) mU (tm 0 (by omega)) fun j => m0 _
  have b4 := few_large (h := h) (fun j => m (j + 1)) (ma p U) mU (tm 1 le_rfl) fun j => m0 _
  set A1 := {j ∈ range h | 5 * (#U : ℝ) < h * s (j + 0)}
  set A2 := {j ∈ range h | 5 * (#U : ℝ) < h * s (j + 1)}
  set A3 := {j ∈ range h | 5 * ma p U < h * m (j + 0)}
  set A4 := {j ∈ range h | 5 * ma p U < h * m (j + 1)}
  let J : Finset ℕ := range h \ (A1 ∪ A2 ∪ (A3 ∪ A4))
  have cJ : (h : ℝ) ≤ 5 * #J := by
    have h1 : h ≤ #J + (#A1 + #A2 + (#A3 + #A4)) := by
      have h2 := le_card_sdiff (A1 ∪ A2 ∪ (A3 ∪ A4)) (range h)
      have h3 := card_union_le (A1 ∪ A2) (A3 ∪ A4)
      have h4 := card_union_le A1 A2
      have h5 := card_union_le A3 A4
      rw [card_range] at h2
      change h ≤ #(range h \ (A1 ∪ A2 ∪ (A3 ∪ A4))) + _
      omega
    have h1' : (h : ℝ) ≤ #J + (#A1 + #A2 + (#A3 + #A4)) := by exact_mod_cast h1
    linarith
  have Jh : ∀ j ∈ J, j < h := fun j hj => mem_range.1 (mem_sdiff.1 hj).1
  set X := (#U : ℝ) * ma p U with hX
  have PJ : ∀ j ∈ J, h ^ 2 * (P j * P (j + 1)) ≤ 25 * X := by
    intro j hj
    have hj' := (mem_sdiff.1 hj).2
    have hr := (mem_sdiff.1 hj).1
    simp only [A1, A2, A3, A4, mem_union, mem_filter, hr, true_and, not_or, not_lt, add_zero] at hj'
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hj'
    have q1 : h ^ 2 * P j ^ 2 ≤ 25 * X := by
      calc (h : ℝ) ^ 2 * P j ^ 2 ≤ h ^ 2 * (s j * m j) :=
            mul_le_mul_of_nonneg_left (Psq j) (by positivity)
        _ = (h * s j) * (h * m j) := by ring
        _ ≤ (5 * #U) * (5 * ma p U) :=
            mul_le_mul h1 h3 (mul_nonneg hh'.le (m0 j)) (by positivity)
        _ = _ := by rw [hX]; ring
    have q2 : h ^ 2 * P (j + 1) ^ 2 ≤ 25 * X := by
      calc (h : ℝ) ^ 2 * P (j + 1) ^ 2 ≤ h ^ 2 * (s (j + 1) * m (j + 1)) :=
            mul_le_mul_of_nonneg_left (Psq (j + 1)) (by positivity)
        _ = (h * s (j + 1)) * (h * m (j + 1)) := by ring
        _ ≤ (5 * #U) * (5 * ma p U) :=
            mul_le_mul h2 h4 (mul_nonneg hh'.le (m0 _)) (by positivity)
        _ = _ := by rw [hX]; ring
    have q3 := mul_nonneg (sq_nonneg (h : ℝ)) (sq_nonneg (P j - P (j + 1)))
    nlinarith
  -- the cutoff
  let g : V → ℕ := fun u => #{j ∈ J | u ∈ Wl G K (j + 1)}
  have step : ∀ u v, G.Adj u v → g u ≤ g v + 1 := by
    intro u v huv
    have h1 : #({j ∈ J | u ∈ Wl G K (j + 1)} \ {j ∈ J | v ∈ Wl G K (j + 1)}) ≤ 1 := by
      rw [card_le_one]
      have aux : ∀ i j, i < j → u ∈ Wl G K (i + 1) → v ∈ Wl G K (j + 1) := fun i j hij hi =>
        Wl_mono G K (by omega) (Wl_adj G hi huv)
      intro i hi j hj
      simp only [mem_sdiff, mem_filter, not_and] at hi hj
      rcases lt_trichotomy i j with hij | hij | hij
      · exact absurd (aux i j hij hi.1.2) (hj.2 hj.1.1)
      · exact hij
      · exact absurd (aux j i hij hj.1.2) (hi.2 hi.1.1)
    have h2 := le_card_sdiff {j ∈ J | v ∈ Wl G K (j + 1)} {j ∈ J | u ∈ Wl G K (j + 1)}
    simp only [g]; omega
  let ind : V → V → ℕ → ℝ := fun u v j =>
    if u ∈ Lv G K j ∧ v ∈ Lv G K (j + 1) then 1 else 0
  have i0 : ∀ u v j, 0 ≤ ind u v j := fun u v j => by simp only [ind]; split_ifs <;> norm_num
  have cross : ∀ u v, G.Adj u v → g v < g u → 1 ≤ ∑ j ∈ J, ind u v j := by
    intro u v huv hlt
    have h1 : ¬{j ∈ J | u ∈ Wl G K (j + 1)} ⊆ {j ∈ J | v ∈ Wl G K (j + 1)} := fun hs =>
      absurd (card_le_card hs) (not_le.2 hlt)
    obtain ⟨j, hj1, hj2⟩ := not_subset.1 h1
    simp only [mem_filter, not_and] at hj1 hj2
    have hv := hj2 hj1.1
    have h2 : ind u v j = 1 := by
      simp only [ind]; rw [if_pos]
      refine ⟨mem_sdiff.2 ⟨hj1.2, fun h3 => hv (Wl_adj G h3 huv)⟩,
        mem_sdiff.2 ⟨Wl_adj G hj1.2 huv, hv⟩⟩
    rw [← h2]
    exact single_le_sum (f := fun j => ind u v j) (fun j _ => i0 u v j) hj1.1
  have gU : ∀ u v, G.Adj u v → 0 < g u → u ∈ U ∧ v ∈ U := by
    intro u v huv hpos
    obtain ⟨j, hj⟩ := card_pos.1 hpos
    obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
    have := Jh j hj1
    exact ⟨Wl_mono G K (by omega) hj2, Wl_mono G K (by omega) (Wl_adj G hj2 huv)⟩
  have pair : ∀ u v, G.Adj u v →
      (g u : ℝ) ^ 2 + (g v : ℝ) ^ 2 + 2 * (e u * e v) * (g u * g v)
        ≤ ∑ j ∈ J, ind u v j + ∑ j ∈ J, ind v u j := by
    intro u v huv
    have n1 := sum_nonneg fun j (_ : j ∈ J) => i0 u v j
    have n2 := sum_nonneg fun j (_ : j ∈ J) => i0 v u j
    by_cases hz : g u = 0 ∧ g v = 0
    · rw [hz.1, hz.2]; push_cast; linarith
    · have hUU : u ∈ U ∧ v ∈ U := by
        by_cases h1 : g u = 0
        · have : 0 < g v := Nat.pos_of_ne_zero fun h2 => hz ⟨h1, h2⟩
          exact (gU v u huv.symm this).symm
        · exact gU u v huv (Nat.pos_of_ne_zero h1)
      rw [e2 u v hUU.1 hUU.2 huv]
      have s1 := step u v huv
      have s2 := step v u huv.symm
      rcases lt_trichotomy (g u) (g v) with hlt | heq | hlt
      · have h1 := cross v u huv.symm hlt
        have h2 : (g v : ℝ) = g u + 1 := by exact_mod_cast (by omega : g v = g u + 1)
        rw [h2]; nlinarith
      · rw [heq]; nlinarith
      · have h1 := cross u v huv hlt
        have h2 : (g u : ℝ) = g v + 1 := by exact_mod_cast (by omega : g u = g v + 1)
        rw [h2]; nlinarith
  let y : V → ℝ := fun v => e v * g v * p v
  let a : V → V → ℝ := fun u v => G.adjMatrix ℝ u v
  have a0 : ∀ u v, 0 ≤ a u v := fun u v => by
    simp only [a, SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have as : ∀ u v, a u v = a v u := fun u v => by
    simp only [a, SimpleGraph.adjMatrix_apply, G.adj_comm]
  have hy : y ⬝ᵥ y = ∑ v, (g v : ℝ) ^ 2 * p v ^ 2 := sum_congr rfl fun v _ => by
    simp only [y]; linear_combination (g v : ℝ) ^ 2 * p v ^ 2 * e1 v
  have E1 : l * (y ⬝ᵥ y) = ∑ u, ∑ v, a u v * (p u * p v) * (g u : ℝ) ^ 2 := by
    rw [hy, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    have h1 := congrFun hp u
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    calc l * ((g u : ℝ) ^ 2 * p u ^ 2) = (g u : ℝ) ^ 2 * p u * (l * p u) := by ring
      _ = _ := by rw [← h1, mul_sum]; exact sum_congr rfl fun v _ => by simp only [a]; ring
  have E1' : l * (y ⬝ᵥ y) = ∑ u, ∑ v, a u v * (p u * p v) * (g v : ℝ) ^ 2 := by
    rw [E1, sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [as]; ring
  have E2 : y ⬝ᵥ G.adjMatrix ℝ *ᵥ y = ∑ u, ∑ v, a u v * (p u * p v) * (e u * e v * (g u * g v)) := by
    simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp only [y, a]; ring
  have E3 : 2 * ((l + b) * (y ⬝ᵥ y))
      ≤ ∑ u, ∑ v, p u * p v * (∑ j ∈ J, ind u v j + ∑ j ∈ J, ind v u j) := by
    have h1 := hb y
    have h2 : 2 * ((l + b) * (y ⬝ᵥ y)) ≤ l * (y ⬝ᵥ y) + l * (y ⬝ᵥ y)
        + 2 * (y ⬝ᵥ G.adjMatrix ℝ *ᵥ y) := by linarith
    refine h2.trans ?_
    conv_lhs => rw [E2]; arg 1; arg 1; rw [E1]
    conv_lhs => arg 1; arg 2; rw [E1']
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have n1 := sum_nonneg fun j (_ : j ∈ J) => i0 u v j
    have n2 := sum_nonneg fun j (_ : j ∈ J) => i0 v u j
    have pp := mul_nonneg (p0 u) (p0 v)
    by_cases huv : G.Adj u v
    · have h3 : a u v = 1 := by simp [a, SimpleGraph.adjMatrix_apply, huv]
      have h4 := mul_le_mul_of_nonneg_left (pair u v huv) pp
      rw [h3]; linarith
    · have h3 : a u v = 0 := by simp [a, SimpleGraph.adjMatrix_apply, huv]
      rw [h3]; have := mul_nonneg pp (add_nonneg n1 n2); linarith
  have E4 : ∑ u, ∑ v, p u * p v * ∑ j ∈ J, ind u v j = ∑ j ∈ J, P j * P (j + 1) := by
    have h1 : ∀ j, P j * P (j + 1) = ∑ u, ∑ v, p u * p v * ind u v j := by
      intro j
      have h2 : ∀ i, P i = ∑ u, if u ∈ Lv G K i then p u else 0 := fun i => by
        rw [sum_ite_mem, univ_inter]
      rw [h2, h2, sum_mul_sum]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      simp only [ind]
      by_cases q1 : u ∈ Lv G K j <;> by_cases q2 : v ∈ Lv G K (j + 1) <;> simp [q1, q2]
    simp only [h1, mul_sum]
    rw [sum_comm]
    conv_lhs => arg 2; ext u; rw [sum_comm]
    rw [sum_comm]
    conv_rhs => arg 2; ext j; rw [sum_comm]
  have E5 : ∑ u, ∑ v, p u * p v * ∑ j ∈ J, ind v u j = ∑ j ∈ J, P j * P (j + 1) := by
    rw [← E4, sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have E6 : (l + b) * (y ⬝ᵥ y) ≤ ∑ j ∈ J, P j * P (j + 1) := by
    simp only [mul_add, sum_add_distrib] at E3
    rw [E4, E5] at E3
    linarith
  have E7 : (#J : ℝ) ^ 2 * ma p K ≤ y ⬝ᵥ y := by
    rw [hy, ma, mul_sum]
    refine (sum_le_sum fun v hv => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ K) fun v _ _ => by positivity)
    have : g v = #J := by
      simp only [g]; congr 1
      exact filter_true_of_mem fun j _ => sub_Wl G K (by omega) hv
    rw [this]
  have J0 : (0 : ℝ) < #J := by linarith
  have E8 : h ^ 2 * ∑ j ∈ J, P j * P (j + 1) ≤ #J * (25 * X) := by
    rw [mul_sum]
    refine (sum_le_sum PJ).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  have E9 : (#J : ℝ) * (h ^ 2 * ((l + b) * (#J * ma p K))) ≤ #J * (25 * X) := by
    have h1 := mul_le_mul_of_nonneg_left E7 hlb
    have h2 := mul_le_mul_of_nonneg_left (h1.trans E6) (sq_nonneg (h : ℝ))
    calc _ = (h : ℝ) ^ 2 * ((l + b) * ((#J : ℝ) ^ 2 * ma p K)) := by ring
      _ ≤ _ := h2.trans E8
  have E10 := le_of_mul_le_mul_left E9 J0
  have E11 : (l + b) * ma p K * h ^ 2 * h ≤ (l + b) * ma p K * h ^ 2 * (5 * #J) :=
    mul_le_mul_of_nonneg_left cJ (by positivity)
  calc (l + b) * ma p K * h ^ 3 = (l + b) * ma p K * h ^ 2 * h := by ring
    _ ≤ (l + b) * ma p K * h ^ 2 * (5 * #J) := E11
    _ = 5 * (h ^ 2 * ((l + b) * (#J * ma p K))) := by ring
    _ ≤ 5 * (25 * X) := mul_le_mul_of_nonneg_left E10 (by norm_num)
    _ = _ := by ring

end

/-! ### Clusters -/

omit [Fintype V] [DecidableEq V] in
/-- growing a ball until it stops growing fast -/
lemma descend (m : ℕ → ℝ) (m1 : ∀ ρ, m ρ ≤ 1) (s : ℕ → ℕ) (L : ℕ) :
    ∀ ρ, (1 / 4 : ℝ) ^ L ≤ m ρ → ∃ ρ' L', L' ≤ L ∧ 0 < m ρ' ∧ m ρ' ≤ 4 * (1 / 4 : ℝ) ^ L' ∧
      m (ρ' + s L') ≤ 4 * m ρ' ∧
      ρ' + ∑ j ∈ range (L' + 1), s j ≤ ρ + ∑ j ∈ range (L + 1), s j := by
  induction L with
  | zero =>
    intro ρ hρ
    rw [pow_zero] at hρ
    exact ⟨ρ, 0, le_rfl, by linarith, by linarith [m1 ρ, pow_zero (1 / 4 : ℝ)],
      by linarith [m1 (ρ + s 0)], le_rfl⟩
  | succ L ih =>
    intro ρ hρ
    have h0 : (0 : ℝ) < (1 / 4) ^ (L + 1) := by positivity
    have h4 : (4 : ℝ) * (1 / 4) ^ (L + 1) = (1 / 4) ^ L := by rw [pow_succ]; ring
    by_cases c1 : (1 / 4 : ℝ) ^ L ≤ m ρ
    · obtain ⟨ρ', L', a1, a2, a3, a4, a5⟩ := ih ρ c1
      refine ⟨ρ', L', by omega, a2, a3, a4, ?_⟩
      rw [sum_range_succ _ (L + 1)]; omega
    · by_cases c2 : m (ρ + s (L + 1)) ≤ 4 * m ρ
      · exact ⟨ρ, L + 1, le_rfl, by linarith, by linarith, c2, le_rfl⟩
      · obtain ⟨ρ', L', a1, a2, a3, a4, a5⟩ := ih (ρ + s (L + 1)) (by linarith)
        refine ⟨ρ', L', by omega, a2, a3, a4, ?_⟩
        rw [sum_range_succ _ (L + 1)]; omega

omit [Fintype V] in
lemma ma_split (p : V → ℝ) (H W : Finset V) : ma p H = ma p (W ∩ H) + ma p (H \ W) := by
  rw [ma, ma, ma, inter_comm, sum_inter_add_sum_sdiff]

omit [DecidableEq V] in
lemma Wl_sub {S T : Finset V} (h : S ⊆ T) (r : ℕ) : Wl G S r ⊆ Wl G T r := fun x hx => by
  rw [mem_Wl] at hx ⊢
  obtain ⟨y, hy, w⟩ := hx
  exact ⟨y, h hy, w⟩

/-- the clusters of one class have disjoint neighbourhoods -/
lemma packing {p : V → ℝ} (p1 : ∀ S, ma p S ≤ 1) {n : ℝ} {r N : ℕ} (h : ℕ → ℕ)
    (ε : ℕ → ℝ) (room : 1 + ∑ j ∈ range (N + 1), 2 * h j ≤ r)
    (start : ∀ H, 1 / 2 < ma p H → ∃ v, (1 / 4 : ℝ) ^ N ≤ ma p (Wl G {v} (1 + 1) ∩ H))
    (key : ∀ v ρ L K, L ≤ N → K ⊆ Wl G {v} (ρ + 1) → ρ + h L ≤ r → ma p K ≤ 4 * (1 / 4 : ℝ) ^ L →
      ma p K ≤ ε L * (#(Wl G K (h L + 1)) / n + ma p (Wl G K (h L + 1)))) (c : ℕ) :
    ∀ H : Finset V, #H ≤ c → ∃ A : ℕ → Finset V, (∀ L, A L ⊆ Wl G H (h L + 1)) ∧
      ma p H - 1 / 2 ≤ ∑ L ∈ range (N + 1), 4 * (ε L * (#(A L) / n + ma p (A L))) := by
  induction c with
  | zero =>
    intro H hH
    have : H = ∅ := card_eq_zero.1 (by omega)
    refine ⟨fun _ => ∅, fun _ => empty_subset _, ?_⟩
    rw [this]; simp [ma]
  | succ c ih =>
    intro H hH
    by_cases hm : 1 / 2 < ma p H
    swap
    · refine ⟨fun _ => ∅, fun _ => empty_subset _, ?_⟩
      simp only [ma, card_empty, sum_empty]
      have : ma p H - 1 / 2 ≤ 0 := by linarith
      simpa [ma] using this
    obtain ⟨v, hv⟩ := start H hm
    obtain ⟨ρ, L, a1, a2, a3, a4, a5⟩ :=
      descend (fun ρ => ma p (Wl G {v} (ρ + 1) ∩ H)) (fun _ => p1 _) (fun j => 2 * h j) N 1 hv
    beta_reduce at a2 a3 a4 a5
    set K := Wl G {v} (ρ + 1) ∩ H with hK
    set W := Wl G {v} (ρ + 2 * h L + 1) with hW
    have KW : K ⊆ W := inter_subset_left.trans (Wl_mono G _ (by omega))
    have Kne : K.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne] at a2; simp [ma] at a2
    have hcard : #(H \ W) ≤ c := by
      obtain ⟨x, hx⟩ := Kne
      have : H \ W ⊂ H := (ssubset_iff_of_subset sdiff_subset).2
        ⟨x, (mem_inter.1 hx).2, fun h => (mem_sdiff.1 h).2 (KW hx)⟩
      have := card_lt_card this
      omega
    obtain ⟨A, A1, A2⟩ := ih (H \ W) hcard
    have hL : ρ + h L ≤ r := by
      rw [sum_range_succ] at a5; omega
    have k1 := key v ρ L K a1 inter_subset_left hL a3
    set U := Wl G K (h L + 1) with hU
    have disj : Disjoint U (A L) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨x, hx, hx'⟩ := Wl_sep G hz (A1 L hz')
      exact (mem_sdiff.1 hx).2 (Wl_ball G inter_subset_left hx')
    refine ⟨Function.update A L (U ∪ A L), fun j => ?_, ?_⟩
    · by_cases hj : j = L
      · subst hj
        rw [Function.update_self]
        exact union_subset (Wl_sub G inter_subset_right _) ((A1 j).trans (Wl_sub G sdiff_subset _))
      · rw [Function.update_of_ne hj]
        exact (A1 j).trans (Wl_sub G sdiff_subset _)
    · have e1 := ma_split p H W
      have hLr : L ∈ range (N + 1) := mem_range.2 (by omega)
      rw [← add_sum_erase _ _ hLr] at A2 ⊢
      rw [Function.update_self, card_union_of_disjoint disj]
      have e2 : ma p (U ∪ A L) = ma p U + ma p (A L) := sum_union disj
      have e3 : ∑ j ∈ (range (N + 1)).erase L, 4 * (ε j * (#(Function.update A L (U ∪ A L) j) / n
            + ma p (Function.update A L (U ∪ A L) j)))
          = ∑ j ∈ (range (N + 1)).erase L, 4 * (ε j * (#(A j) / n + ma p (A j))) :=
        sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
      rw [e2, e3]
      push_cast
      have e4 : 4 * (ε L * ((#U + #(A L) : ℝ) / n + (ma p U + ma p (A L))))
          = 4 * (ε L * (#U / n + ma p U)) + 4 * (ε L * (#(A L) / n + ma p (A L))) := by ring
      rw [e4]
      linarith

/-- if no neighbourhood has much mass, then the eigenvalue is small -/
lemma sparse_case [DecidableRel G.Adj] {l : ℝ} {p : V → ℝ} (p0 : ∀ v, 0 ≤ p v)
    (hp : G.adjMatrix ℝ *ᵥ p = l • p) (p1 : ma p univ = 1) {N : ℕ} (H : Finset V)
    (hH : ∀ v, ma p (Wl G {v} (1 + 1) ∩ H) ≤ (1 / 4 : ℝ) ^ N) :
    l * ma p H ≤ (1 / 2 : ℝ) ^ N * Fintype.card V := by
  set n : ℝ := (Fintype.card V : ℝ)
  have h1 : l * ma p H = ∑ v, p v * ∑ u ∈ H, G.adjMatrix ℝ u v * p u := by
    rw [ma, mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    have h2 := congrFun hp u
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    calc l * p u ^ 2 = (l * p u) * p u := by ring
      _ = _ := by rw [← h2, sum_mul]; exact sum_congr rfl fun v _ => by ring
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have h3 : ∀ v, ∑ u ∈ H, G.adjMatrix ℝ u v * p u ≤ (1 / 2 : ℝ) ^ N * √n := by
    intro v
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h4 : ∑ u ∈ H, G.adjMatrix ℝ u v * p u = ∑ u ∈ H with G.Adj u v, p u := by
      rw [sum_filter]
      exact sum_congr rfl fun u _ => by simp [SimpleGraph.adjMatrix_apply]
    rw [h4]
    have h5 : {u ∈ H | G.Adj u v} ⊆ Wl G {v} (1 + 1) ∩ H := fun u hu => by
      obtain ⟨q1, q2⟩ := mem_filter.1 hu
      exact mem_inter.2 ⟨(mem_ball G).2 ⟨q2.symm.toWalk, by simp⟩, q1⟩
    have h6 : (#{u ∈ H | G.Adj u v} : ℝ) ≤ n := Nat.cast_le.2 (card_le_univ _)
    calc (∑ u ∈ H with G.Adj u v, p u) ^ 2 ≤ #{u ∈ H | G.Adj u v} * ma p {u ∈ H | G.Adj u v} :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ n * (1 / 4 : ℝ) ^ N := mul_le_mul h6 ((ma_mono p h5).trans (hH v)) (ma_nonneg _ _) n0
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt n0, ← pow_mul, mul_comm N 2, pow_mul]; norm_num; ring
  have h7 : ∑ v, p v ≤ √n := by
    refine abs_le_of_sq_le_sq' ?_ (Real.sqrt_nonneg _) |>.2
    rw [Real.sq_sqrt n0]
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := p)
    change _ ≤ _ * ma p univ at this
    rw [p1, mul_one] at this
    exact this
  calc l * ma p H ≤ ∑ v, p v * ((1 / 2 : ℝ) ^ N * √n) := by
        rw [h1]; exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h3 v) (p0 v)
    _ = (∑ v, p v) * ((1 / 2 : ℝ) ^ N * √n) := by rw [sum_mul]
    _ ≤ √n * ((1 / 2 : ℝ) ^ N * √n) := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = (1 / 2 : ℝ) ^ N * (√n * √n) := by ring
    _ = _ := by rw [Real.mul_self_sqrt n0]

omit [Fintype V] [DecidableEq V] in
lemma pow_big (k : ℕ) (hk : 11 ≤ k) : 54 * k + 27 ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

omit [Fintype V] [DecidableEq V] in
lemma levels {r : ℕ} (hr : 1000 ≤ r) : ∃ N : ℕ, 9 * (2 * N + 3) ≤ r ∧ (r : ℝ) ^ 3 ≤ 2 ^ N := by
  refine ⟨3 * Nat.clog 2 r, ?_, ?_⟩
  · by_cases hk : 11 ≤ Nat.clog 2 r
    · have h1 := pow_big _ hk
      have h2 := Nat.pow_pred_clog_lt_self (b := 2) (x := r) (by norm_num) (by omega)
      rw [Nat.pred_eq_sub_one] at h2
      omega
    · omega
  · have h1 := Nat.le_pow_clog (b := 2) (by norm_num) r
    have h2 : (r : ℝ) ≤ 2 ^ Nat.clog 2 r := by exact_mod_cast h1
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2 3

variable [DecidableRel G.Adj]

/-- the bound for a normalised eigenvector -/
lemma bound_of_vector {l b : ℝ} {p : V → ℝ} (p0 : ∀ v, 0 ≤ p v)
    (hp : G.adjMatrix ℝ *ᵥ p = l • p) (p1 : ma p univ = 1)
    (hb : ∀ x : V → ℝ, b * (x ⬝ᵥ x) ≤ x ⬝ᵥ G.adjMatrix ℝ *ᵥ x) (bl : b ≤ l)
    {r : ℕ} (hr : 1000 ≤ r)
    (hG : ∀ (v : V) (w : G.Walk v v), Odd w.length → 2 * r + 1 < w.length) :
    (l + b) * r ^ 3 ≤ 10 ^ 9 * Fintype.card V := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨N, N1, N2⟩ := levels hr
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hne : (univ : Finset V).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne] at p1; simp [ma] at p1
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have n0 : 0 < n := by rw [hn, ← card_univ]; exact_mod_cast hne.card_pos
  have hlb : 0 < l + b := by
    by_contra hc
    have : (l + b) * r ^ 3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (by positivity)
    linarith
  let h : ℕ → ℕ := fun L => ⌈(r : ℝ) / 9 * (3 / 4) ^ L⌉₊
  let ε : ℕ → ℝ := fun L => 1 / 81 * (4 / 5) ^ L
  have h1 : ∀ L, (r : ℝ) / 9 * (3 / 4) ^ L ≤ h L := fun L => Nat.le_ceil _
  have h2 : ∀ L, (h L : ℝ) ≤ (r : ℝ) / 9 * (3 / 4) ^ L + 1 := fun L =>
    (Nat.ceil_lt_add_one (by positivity)).le
  have h3 : ∀ L, 0 < h L := fun L => Nat.ceil_pos.2 (by positivity)
  have geo : ∀ (q : ℝ) (_ : 0 ≤ q) (_ : q < 1), ∑ j ∈ range (N + 1), q ^ j ≤ (1 - q)⁻¹ :=
    fun q q0 q1 => by
      rw [geom_sum_eq q1.ne, ← neg_div_neg_eq, div_eq_mul_inv, neg_sub, neg_sub]
      have : 0 ≤ q ^ (N + 1) := by positivity
      exact mul_le_of_le_one_left (inv_nonneg.2 (by linarith)) (by linarith)
  have room : 1 + ∑ j ∈ range (N + 1), 2 * h j ≤ r := by
    have e1 : (1 : ℝ) + ∑ j ∈ range (N + 1), 2 * (h j : ℝ) ≤ r := by
      have e2 : ∑ j ∈ range (N + 1), 2 * (h j : ℝ)
          ≤ ∑ j ∈ range (N + 1), (2 * ((r : ℝ) / 9) * (3 / 4) ^ j + 2) :=
        sum_le_sum fun j _ => by linarith [h2 j]
      rw [sum_add_distrib, ← mul_sum _ _ (2 * ((r : ℝ) / 9)), sum_const, card_range,
        nsmul_eq_mul] at e2
      have e3 := mul_le_mul_of_nonneg_left (geo (3 / 4) (by norm_num) (by norm_num))
        (by positivity : 0 ≤ 2 * ((r : ℝ) / 9))
      have e4 : (9 : ℝ) * (2 * N + 3) ≤ r := by exact_mod_cast N1
      push_cast at e2
      rw [show (1 - 3 / 4 : ℝ)⁻¹ = 4 by norm_num] at e3
      linarith
    exact_mod_cast e1
  have start : ∀ H, 1 / 2 < ma p H → ∃ v, (1 / 4 : ℝ) ^ N ≤ ma p (Wl G {v} (1 + 1) ∩ H) := by
    intro H hH
    by_contra hc
    push Not at hc
    have e1 := sparse_case G p0 hp p1 H fun v => (hc v).le
    have l0 : 0 < l := by linarith
    have e2 : l / 2 < (1 / 2 : ℝ) ^ N * n := by nlinarith
    have e3 : (1 / 2 : ℝ) ^ N * r ^ 3 ≤ 1 := by
      calc _ ≤ (1 / 2 : ℝ) ^ N * 2 ^ N := mul_le_mul_of_nonneg_left N2 (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    have e4 : (l + b) * r ^ 3 ≤ 4 * ((1 / 2 : ℝ) ^ N * n) * r ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e5 := mul_le_mul_of_nonneg_left e3 n0.le
    linarith
  have key : ∀ v ρ L K, L ≤ N → K ⊆ Wl G {v} (ρ + 1) → ρ + h L ≤ r →
      ma p K ≤ 4 * (1 / 4 : ℝ) ^ L →
      ma p K ≤ ε L * (#(Wl G K (h L + 1)) / n + ma p (Wl G K (h L + 1))) := by
    intro v ρ L K _ hK hρ hm
    obtain ⟨e, e1, e2⟩ := exists_sign G hG v
    have sub : Wl G K (h L + 1) ⊆ Wl G {v} (r + 1) :=
      (Wl_ball G hK).trans (Wl_mono G _ (by omega))
    have t := test_bound G p0 hp hb hlb.le K (h3 L) e e1 fun x y hx hy => e2 x y (sub hx) (sub hy)
    set U := Wl G K (h L + 1)
    set M := ma p K
    set S := ma p U
    have M0 : 0 ≤ M := ma_nonneg _ _
    have S0 : 0 ≤ S := ma_nonneg _ _
    have hL0 : (0 : ℝ) < h L := by exact_mod_cast h3 L
    have ε0 : 0 < ε L := by positivity
    set c : ℝ := (#U : ℝ)
    have c0 : 0 ≤ c := Nat.cast_nonneg _
    -- the size of the main factor
    have big : 500 * (1 / 4 : ℝ) ^ L * n ≤ 4 * ε L ^ 2 * ((l + b) * h L ^ 3) := by
      have q1 : ((r : ℝ) / 9 * (3 / 4) ^ L) ^ 3 ≤ h L ^ 3 :=
        pow_le_pow_left₀ (by positivity) (h1 L) 3
      have q2 : (1 / 4 : ℝ) ^ L ≤ ((4 / 5) ^ L) ^ 2 * ((3 / 4) ^ L) ^ 3 := by
        rw [← pow_mul, ← pow_mul, mul_comm L 2, mul_comm L 3, pow_mul, pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) L
      have q3 := mul_le_mul_of_nonneg_left q1 hlb.le
      calc 500 * (1 / 4 : ℝ) ^ L * n
          ≤ 500 * (((4 / 5) ^ L) ^ 2 * ((3 / 4) ^ L) ^ 3) * n := by gcongr
        _ ≤ 4 * (1 / 81) ^ 2 * (1 / 729) * (((4 / 5 : ℝ) ^ L) ^ 2 * ((3 / 4) ^ L) ^ 3)
              * (10 ^ 9 * n) := by
            have : 0 ≤ ((4 / 5 : ℝ) ^ L) ^ 2 * ((3 / 4) ^ L) ^ 3 * n := by positivity
            linarith
        _ ≤ 4 * (1 / 81) ^ 2 * (1 / 729) * (((4 / 5 : ℝ) ^ L) ^ 2 * ((3 / 4) ^ L) ^ 3)
              * ((l + b) * r ^ 3) := mul_le_mul_of_nonneg_left hcon.le (by positivity)
        _ = 4 * ε L ^ 2 * ((l + b) * ((r : ℝ) / 9 * (3 / 4) ^ L) ^ 3) := by
            simp only [ε]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left q3 (by positivity)
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    set X := (l + b) * (h L : ℝ) ^ 3
    have X0 : 0 < X := by positivity
    have t' : X * M ≤ 125 * (c * S) := by simp only [X]; linarith
    have s1 : X * M ^ 2 ≤ 500 * (1 / 4 : ℝ) ^ L * (c * S) := by
      calc X * M ^ 2 = M * (X * M) := by ring
        _ ≤ M * (125 * (c * S)) := mul_le_mul_of_nonneg_left t' M0
        _ ≤ (4 * (1 / 4 : ℝ) ^ L) * (125 * (c * S)) :=
            mul_le_mul_of_nonneg_right hm (by positivity)
        _ = _ := by ring
    have s2 : 4 * (c / n * S) ≤ (c / n + S) ^ 2 := by nlinarith [sq_nonneg (c / n - S)]
    have s3 : X * M ^ 2 ≤ X * (ε L * (c / n + S)) ^ 2 := by
      calc X * M ^ 2 ≤ 500 * (1 / 4 : ℝ) ^ L * (c * S) := s1
        _ = 500 * (1 / 4 : ℝ) ^ L * n * (c / n * S) := by field_simp
        _ ≤ 4 * ε L ^ 2 * X * (c / n * S) := mul_le_mul_of_nonneg_right big (by positivity)
        _ = ε L ^ 2 * X * (4 * (c / n * S)) := by ring
        _ ≤ ε L ^ 2 * X * (c / n + S) ^ 2 := mul_le_mul_of_nonneg_left s2 (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_left s3 X0
  have p1' : ∀ S, ma p S ≤ 1 := fun S => (ma_mono p (subset_univ S)).trans_eq p1
  obtain ⟨A, _, hA⟩ := packing G p1' h ε room start key _ univ le_rfl
  have f1 : ∑ L ∈ range (N + 1), 4 * (ε L * (#(A L) / n + ma p (A L)))
      ≤ ∑ L ∈ range (N + 1), 8 / 81 * (4 / 5 : ℝ) ^ L := by
    refine sum_le_sum fun L _ => ?_
    have g1 : (#(A L) : ℝ) / n ≤ 1 := by
      rw [div_le_one n0]; exact Nat.cast_le.2 (card_le_univ _)
    have g2 : ε L * (#(A L) / n + ma p (A L)) ≤ ε L * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [p1' (A L)]) (by positivity)
    have g3 : ε L = 1 / 81 * (4 / 5 : ℝ) ^ L := rfl
    linarith
  rw [← mul_sum _ _ (8 / 81 : ℝ)] at f1
  have f2 := geo (4 / 5) (by norm_num) (by norm_num)
  rw [show (1 - 4 / 5 : ℝ)⁻¹ = 5 by norm_num] at f2
  rw [p1] at hA
  linarith

/-- **Theorem.** A graph on `n` vertices without closed walks of odd length at most `2 r + 1`
satisfies `(λ₁ + λₙ) r ^ 3 ≤ 10 ^ 9 n`. -/
theorem odd_girth_bound (hA : (G.adjMatrix ℝ).IsHermitian) (h : 0 < Fintype.card V)
    (h' : Fintype.card V - 1 < Fintype.card V) (r : ℕ)
    (hG : ∀ (v : V) (w : G.Walk v v), Odd w.length → 2 * r + 1 < w.length) :
    (hA.eigenvalues₀ ⟨0, h⟩ + hA.eigenvalues₀ ⟨Fintype.card V - 1, h'⟩) * r ^ 3
      ≤ 10 ^ 9 * Fintype.card V := by
  have hA0 : ∀ u v, 0 ≤ G.adjMatrix ℝ u v := fun u v => by
    rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  obtain ⟨p, p0, pp, hp⟩ := exists_perron hA hA0 h
  have hb := form_bot hA h'
  have bl : hA.eigenvalues₀ ⟨Fintype.card V - 1, h'⟩ ≤ hA.eigenvalues₀ ⟨0, h⟩ :=
    hA.eigenvalues₀_antitone (Fin.mk_le_of_le_val (Nat.zero_le _))
  set l := hA.eigenvalues₀ ⟨0, h⟩
  set b := hA.eigenvalues₀ ⟨Fintype.card V - 1, h'⟩
  have s0 : 0 < √(p ⬝ᵥ p) := Real.sqrt_pos.2 pp
  set s := (√(p ⬝ᵥ p))⁻¹ with hs
  have s0' : 0 < s := inv_pos.2 s0
  have q1 : ma (s • p) univ = 1 := by
    have : ma (s • p) univ = s ^ 2 * (p ⬝ᵥ p) := by
      simp only [ma, dotProduct, mul_sum, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun v _ => by ring
    rw [this, hs, inv_pow, Real.sq_sqrt pp.le, inv_mul_cancel₀ pp.ne']
  have q0 : ∀ v, 0 ≤ (s • p) v := fun v => mul_nonneg s0'.le (p0 v)
  have qp : G.adjMatrix ℝ *ᵥ (s • p) = l • (s • p) := by
    rw [mulVec_smul, hp, smul_comm]
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast h
  by_cases hr : 1000 ≤ r
  · exact bound_of_vector G q0 qp q1 hb bl hr hG
  · -- small `r`: `λ₁ ≤ n`
    have h1 := sparse_case G q0 qp q1 (N := 0) univ fun v => by
      rw [pow_zero, ← q1]; exact ma_mono _ (subset_univ _)
    rw [q1, pow_zero, one_mul, mul_one] at h1
    -- `λₙ ≤ 0`
    have h2 : b ≤ 0 := by
      obtain ⟨v⟩ := Fintype.card_pos_iff.1 h
      have := hb (Pi.single v 1)
      simpa [SimpleGraph.adjMatrix_apply] using this
    have h3 : (r : ℝ) ^ 3 ≤ 10 ^ 9 := by
      have : (r : ℝ) ≤ 10 ^ 3 := by exact_mod_cast (by omega : r ≤ 10 ^ 3)
      calc (r : ℝ) ^ 3 ≤ (10 ^ 3) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) this 3
        _ = _ := by norm_num
    calc (l + b) * (r : ℝ) ^ 3 ≤ Fintype.card V * (r : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ Fintype.card V * 10 ^ 9 := mul_le_mul_of_nonneg_left h3 n0.le
      _ = _ := by ring

/-! ### The smallest eigenvalue of the signless Laplacian -/

section
variable [DecidableRel G.Adj]

lemma test_bound_signless {q : ℝ}
    (hb : ∀ x : V → ℝ, q * (x ⬝ᵥ x) ≤ x ⬝ᵥ (diagonal (fun v => (G.degree v : ℝ)) + G.adjMatrix ℝ) *ᵥ x)
    (hq : 0 ≤ q)
    (K : Finset V) {h : ℕ} (hh : 0 < h) (e : V → ℝ) (e1 : ∀ x, e x * e x = 1)
    (e2 : ∀ x y, x ∈ Wl G K (h + 1) → y ∈ Wl G K (h + 1) → G.Adj x y → e x * e y = -1) :
    q * #K * h ^ 3 ≤ 125 * (#(Wl G K (h + 1)) * #(Wl G K (h + 1)) : ℝ) := by
  let p : V → ℝ := fun _ => 1
  have p0 : ∀ v, 0 ≤ p v := fun _ => zero_le_one
  have mp : ∀ S : Finset V, (#S : ℝ) = ma p S := fun S => by simp [ma, p]
  have hlb : 0 ≤ q := hq
  suffices H : q * ma p K * h ^ 3 ≤ 125 * (#(Wl G K (h + 1)) * ma p (Wl G K (h + 1))) by
    rwa [← mp, ← mp] at H
  set U := Wl G K (h + 1) with hU
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have KU : K ⊆ U := sub_Wl G K (by omega)
  rcases (ma_nonneg p K).eq_or_lt with hK | hK
  · rw [← hK]; have := ma_nonneg p U; simp only [mul_zero, zero_mul]; positivity
  have mU : 0 < ma p U := hK.trans_le (ma_mono p KU)
  have cU : (0 : ℝ) < #U := by
    have : U.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne] at mU; simp [ma] at mU
    exact_mod_cast this.card_pos
  -- levels
  have LU : ∀ j, j ≤ h → Lv G K j ⊆ U := fun j hj =>
    sdiff_subset.trans (Wl_mono G K (by omega))
  have tot : ∀ (f : V → ℝ), (∀ v, 0 ≤ f v) → ∀ s : ℕ, s ≤ 1 →
      ∑ j ∈ range h, ∑ v ∈ Lv G K (j + s), f v ≤ ∑ v ∈ U, f v := by
    intro f f0 s hs
    rw [← sum_biUnion]
    · refine sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => f0 v
      intro v hv
      obtain ⟨j, hj, hv⟩ := mem_biUnion.1 hv
      exact LU (j + s) (by have := mem_range.1 hj; omega) hv
    · intro i _ j _ hij
      exact Lv_disj G K (by omega)
  let s : ℕ → ℝ := fun j => #(Lv G K j)
  let m : ℕ → ℝ := fun j => ma p (Lv G K j)
  let P : ℕ → ℝ := fun j => ∑ v ∈ Lv G K j, p v
  have P0 : ∀ j, 0 ≤ P j := fun j => sum_nonneg fun v _ => p0 v
  have Psq : ∀ j, P j ^ 2 ≤ s j * m j := fun j => sq_sum_le_card_mul_sum_sq
  have ts : ∀ t : ℕ, t ≤ 1 → ∑ j ∈ range h, s (j + t) ≤ #U := fun t ht => by
    have := tot (fun _ => 1) (fun _ => zero_le_one) t ht
    simpa [s] using this
  have tm : ∀ t : ℕ, t ≤ 1 → ∑ j ∈ range h, m (j + t) ≤ ma p U := fun t ht =>
    tot (fun v => p v ^ 2) (fun _ => sq_nonneg _) t ht
  have s0 : ∀ j, 0 ≤ s j := fun j => Nat.cast_nonneg _
  have m0 : ∀ j, 0 ≤ m j := fun j => ma_nonneg p _
  have b1 := few_large (h := h) (fun j => s (j + 0)) #U cU (ts 0 (by omega)) fun j => s0 _
  have b2 := few_large (h := h) (fun j => s (j + 1)) #U cU (ts 1 le_rfl) fun j => s0 _
  have b3 := few_large (h := h) (fun j => m (j + 0)) (ma p U) mU (tm 0 (by omega)) fun j => m0 _
  have b4 := few_large (h := h) (fun j => m (j + 1)) (ma p U) mU (tm 1 le_rfl) fun j => m0 _
  set A1 := {j ∈ range h | 5 * (#U : ℝ) < h * s (j + 0)}
  set A2 := {j ∈ range h | 5 * (#U : ℝ) < h * s (j + 1)}
  set A3 := {j ∈ range h | 5 * ma p U < h * m (j + 0)}
  set A4 := {j ∈ range h | 5 * ma p U < h * m (j + 1)}
  let J : Finset ℕ := range h \ (A1 ∪ A2 ∪ (A3 ∪ A4))
  have cJ : (h : ℝ) ≤ 5 * #J := by
    have h1 : h ≤ #J + (#A1 + #A2 + (#A3 + #A4)) := by
      have h2 := le_card_sdiff (A1 ∪ A2 ∪ (A3 ∪ A4)) (range h)
      have h3 := card_union_le (A1 ∪ A2) (A3 ∪ A4)
      have h4 := card_union_le A1 A2
      have h5 := card_union_le A3 A4
      rw [card_range] at h2
      change h ≤ #(range h \ (A1 ∪ A2 ∪ (A3 ∪ A4))) + _
      omega
    have h1' : (h : ℝ) ≤ #J + (#A1 + #A2 + (#A3 + #A4)) := by exact_mod_cast h1
    linarith
  have Jh : ∀ j ∈ J, j < h := fun j hj => mem_range.1 (mem_sdiff.1 hj).1
  set X := (#U : ℝ) * ma p U with hX
  have PJ : ∀ j ∈ J, h ^ 2 * (P j * P (j + 1)) ≤ 25 * X := by
    intro j hj
    have hj' := (mem_sdiff.1 hj).2
    have hr := (mem_sdiff.1 hj).1
    simp only [A1, A2, A3, A4, mem_union, mem_filter, hr, true_and, not_or, not_lt, add_zero] at hj'
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hj'
    have q1 : h ^ 2 * P j ^ 2 ≤ 25 * X := by
      calc (h : ℝ) ^ 2 * P j ^ 2 ≤ h ^ 2 * (s j * m j) :=
            mul_le_mul_of_nonneg_left (Psq j) (by positivity)
        _ = (h * s j) * (h * m j) := by ring
        _ ≤ (5 * #U) * (5 * ma p U) :=
            mul_le_mul h1 h3 (mul_nonneg hh'.le (m0 j)) (by positivity)
        _ = _ := by rw [hX]; ring
    have q2 : h ^ 2 * P (j + 1) ^ 2 ≤ 25 * X := by
      calc (h : ℝ) ^ 2 * P (j + 1) ^ 2 ≤ h ^ 2 * (s (j + 1) * m (j + 1)) :=
            mul_le_mul_of_nonneg_left (Psq (j + 1)) (by positivity)
        _ = (h * s (j + 1)) * (h * m (j + 1)) := by ring
        _ ≤ (5 * #U) * (5 * ma p U) :=
            mul_le_mul h2 h4 (mul_nonneg hh'.le (m0 _)) (by positivity)
        _ = _ := by rw [hX]; ring
    have q3 := mul_nonneg (sq_nonneg (h : ℝ)) (sq_nonneg (P j - P (j + 1)))
    nlinarith
  -- the cutoff
  let g : V → ℕ := fun u => #{j ∈ J | u ∈ Wl G K (j + 1)}
  have step : ∀ u v, G.Adj u v → g u ≤ g v + 1 := by
    intro u v huv
    have h1 : #({j ∈ J | u ∈ Wl G K (j + 1)} \ {j ∈ J | v ∈ Wl G K (j + 1)}) ≤ 1 := by
      rw [card_le_one]
      have aux : ∀ i j, i < j → u ∈ Wl G K (i + 1) → v ∈ Wl G K (j + 1) := fun i j hij hi =>
        Wl_mono G K (by omega) (Wl_adj G hi huv)
      intro i hi j hj
      simp only [mem_sdiff, mem_filter, not_and] at hi hj
      rcases lt_trichotomy i j with hij | hij | hij
      · exact absurd (aux i j hij hi.1.2) (hj.2 hj.1.1)
      · exact hij
      · exact absurd (aux j i hij hj.1.2) (hi.2 hi.1.1)
    have h2 := le_card_sdiff {j ∈ J | v ∈ Wl G K (j + 1)} {j ∈ J | u ∈ Wl G K (j + 1)}
    simp only [g]; omega
  let ind : V → V → ℕ → ℝ := fun u v j =>
    if u ∈ Lv G K j ∧ v ∈ Lv G K (j + 1) then 1 else 0
  have i0 : ∀ u v j, 0 ≤ ind u v j := fun u v j => by simp only [ind]; split_ifs <;> norm_num
  have cross : ∀ u v, G.Adj u v → g v < g u → 1 ≤ ∑ j ∈ J, ind u v j := by
    intro u v huv hlt
    have h1 : ¬{j ∈ J | u ∈ Wl G K (j + 1)} ⊆ {j ∈ J | v ∈ Wl G K (j + 1)} := fun hs =>
      absurd (card_le_card hs) (not_le.2 hlt)
    obtain ⟨j, hj1, hj2⟩ := not_subset.1 h1
    simp only [mem_filter, not_and] at hj1 hj2
    have hv := hj2 hj1.1
    have h2 : ind u v j = 1 := by
      simp only [ind]; rw [if_pos]
      refine ⟨mem_sdiff.2 ⟨hj1.2, fun h3 => hv (Wl_adj G h3 huv)⟩,
        mem_sdiff.2 ⟨Wl_adj G hj1.2 huv, hv⟩⟩
    rw [← h2]
    exact single_le_sum (f := fun j => ind u v j) (fun j _ => i0 u v j) hj1.1
  have gU : ∀ u v, G.Adj u v → 0 < g u → u ∈ U ∧ v ∈ U := by
    intro u v huv hpos
    obtain ⟨j, hj⟩ := card_pos.1 hpos
    obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
    have := Jh j hj1
    exact ⟨Wl_mono G K (by omega) hj2, Wl_mono G K (by omega) (Wl_adj G hj2 huv)⟩
  have pair : ∀ u v, G.Adj u v →
      (g u : ℝ) ^ 2 + (g v : ℝ) ^ 2 + 2 * (e u * e v) * (g u * g v)
        ≤ ∑ j ∈ J, ind u v j + ∑ j ∈ J, ind v u j := by
    intro u v huv
    have n1 := sum_nonneg fun j (_ : j ∈ J) => i0 u v j
    have n2 := sum_nonneg fun j (_ : j ∈ J) => i0 v u j
    by_cases hz : g u = 0 ∧ g v = 0
    · rw [hz.1, hz.2]; push_cast; linarith
    · have hUU : u ∈ U ∧ v ∈ U := by
        by_cases h1 : g u = 0
        · have : 0 < g v := Nat.pos_of_ne_zero fun h2 => hz ⟨h1, h2⟩
          exact (gU v u huv.symm this).symm
        · exact gU u v huv (Nat.pos_of_ne_zero h1)
      rw [e2 u v hUU.1 hUU.2 huv]
      have s1 := step u v huv
      have s2 := step v u huv.symm
      rcases lt_trichotomy (g u) (g v) with hlt | heq | hlt
      · have h1 := cross v u huv.symm hlt
        have h2 : (g v : ℝ) = g u + 1 := by exact_mod_cast (by omega : g v = g u + 1)
        rw [h2]; nlinarith
      · rw [heq]; nlinarith
      · have h1 := cross u v huv hlt
        have h2 : (g u : ℝ) = g v + 1 := by exact_mod_cast (by omega : g u = g v + 1)
        rw [h2]; nlinarith
  let y : V → ℝ := fun v => e v * g v * p v
  let a : V → V → ℝ := fun u v => G.adjMatrix ℝ u v
  have a0 : ∀ u v, 0 ≤ a u v := fun u v => by
    simp only [a, SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have as : ∀ u v, a u v = a v u := fun u v => by
    simp only [a, SimpleGraph.adjMatrix_apply, G.adj_comm]
  have hy : y ⬝ᵥ y = ∑ v, (g v : ℝ) ^ 2 * p v ^ 2 := sum_congr rfl fun v _ => by
    simp only [y]; linear_combination (g v : ℝ) ^ 2 * p v ^ 2 * e1 v
  have E1 : y ⬝ᵥ diagonal (fun v => (G.degree v : ℝ)) *ᵥ y
      = ∑ u, ∑ v, a u v * (p u * p v) * (g u : ℝ) ^ 2 := by
    rw [dotProduct]
    refine sum_congr rfl fun u _ => ?_
    have h1 : (G.degree u : ℝ) = ∑ v, a u v := by
      simp only [a, SimpleGraph.adjMatrix_apply, sum_boole]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 2; ext v; simp
    rw [mulVec_diagonal, h1]
    have h2 := e1 u
    simp only [y, p, mul_one]
    calc e u * (g u : ℝ) * ((∑ v, a u v) * (e u * g u))
        = (∑ v, a u v) * (g u : ℝ) ^ 2 * (e u * e u) := by ring
      _ = _ := by rw [h2, mul_one, sum_mul]
  have E1' : y ⬝ᵥ diagonal (fun v => (G.degree v : ℝ)) *ᵥ y
      = ∑ u, ∑ v, a u v * (p u * p v) * (g v : ℝ) ^ 2 := by
    rw [E1, sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [as]
  have E2 : y ⬝ᵥ G.adjMatrix ℝ *ᵥ y = ∑ u, ∑ v, a u v * (p u * p v) * (e u * e v * (g u * g v)) := by
    simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp only [y, a]; ring
  have E3 : 2 * (q * (y ⬝ᵥ y))
      ≤ ∑ u, ∑ v, p u * p v * (∑ j ∈ J, ind u v j + ∑ j ∈ J, ind v u j) := by
    have h1 := hb y
    rw [add_mulVec, dotProduct_add] at h1
    set Dy := y ⬝ᵥ diagonal (fun v => (G.degree v : ℝ)) *ᵥ y
    have h2 : 2 * (q * (y ⬝ᵥ y)) ≤ Dy + Dy + 2 * (y ⬝ᵥ G.adjMatrix ℝ *ᵥ y) := by linarith
    refine h2.trans ?_
    conv_lhs => rw [E2]; arg 1; arg 1; rw [E1]
    conv_lhs => arg 1; arg 2; rw [E1']
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have n1 := sum_nonneg fun j (_ : j ∈ J) => i0 u v j
    have n2 := sum_nonneg fun j (_ : j ∈ J) => i0 v u j
    have pp := mul_nonneg (p0 u) (p0 v)
    by_cases huv : G.Adj u v
    · have h3 : a u v = 1 := by simp [a, SimpleGraph.adjMatrix_apply, huv]
      have h4 := mul_le_mul_of_nonneg_left (pair u v huv) pp
      rw [h3]; linarith
    · have h3 : a u v = 0 := by simp [a, SimpleGraph.adjMatrix_apply, huv]
      rw [h3]; have := mul_nonneg pp (add_nonneg n1 n2); linarith
  have E4 : ∑ u, ∑ v, p u * p v * ∑ j ∈ J, ind u v j = ∑ j ∈ J, P j * P (j + 1) := by
    have h1 : ∀ j, P j * P (j + 1) = ∑ u, ∑ v, p u * p v * ind u v j := by
      intro j
      have h2 : ∀ i, P i = ∑ u, if u ∈ Lv G K i then p u else 0 := fun i => by
        rw [sum_ite_mem, univ_inter]
      rw [h2, h2, sum_mul_sum]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      simp only [ind]
      by_cases q1 : u ∈ Lv G K j <;> by_cases q2 : v ∈ Lv G K (j + 1) <;> simp [q1, q2]
    simp only [h1, mul_sum]
    rw [sum_comm]
    conv_lhs => arg 2; ext u; rw [sum_comm]
    rw [sum_comm]
    conv_rhs => arg 2; ext j; rw [sum_comm]
  have E5 : ∑ u, ∑ v, p u * p v * ∑ j ∈ J, ind v u j = ∑ j ∈ J, P j * P (j + 1) := by
    rw [← E4, sum_comm]
  have E6 : q * (y ⬝ᵥ y) ≤ ∑ j ∈ J, P j * P (j + 1) := by
    simp only [mul_add, sum_add_distrib] at E3
    rw [E4, E5] at E3
    linarith
  have E7 : (#J : ℝ) ^ 2 * ma p K ≤ y ⬝ᵥ y := by
    rw [hy, ma, mul_sum]
    refine (sum_le_sum fun v hv => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ K) fun v _ _ => by positivity)
    have : g v = #J := by
      simp only [g]; congr 1
      exact filter_true_of_mem fun j _ => sub_Wl G K (by omega) hv
    rw [this]
  have J0 : (0 : ℝ) < #J := by linarith
  have E8 : h ^ 2 * ∑ j ∈ J, P j * P (j + 1) ≤ #J * (25 * X) := by
    rw [mul_sum]
    refine (sum_le_sum PJ).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  have E9 : (#J : ℝ) * (h ^ 2 * (q * (#J * ma p K))) ≤ #J * (25 * X) := by
    have h1 := mul_le_mul_of_nonneg_left E7 hlb
    have h2 := mul_le_mul_of_nonneg_left (h1.trans E6) (sq_nonneg (h : ℝ))
    calc _ = (h : ℝ) ^ 2 * (q * ((#J : ℝ) ^ 2 * ma p K)) := by ring
      _ ≤ _ := h2.trans E8
  have E10 := le_of_mul_le_mul_left E9 J0
  have E11 : q * ma p K * h ^ 2 * h ≤ q * ma p K * h ^ 2 * (5 * #J) :=
    mul_le_mul_of_nonneg_left cJ (by positivity)
  calc q * ma p K * h ^ 3 = q * ma p K * h ^ 2 * h := by ring
    _ ≤ q * ma p K * h ^ 2 * (5 * #J) := E11
    _ = 5 * (h ^ 2 * (q * (#J * ma p K))) := by ring
    _ ≤ 5 * (25 * X) := mul_le_mul_of_nonneg_left E10 (by norm_num)
    _ = _ := by ring

end

omit [Fintype V] [DecidableEq V] in
lemma pow_big' (N : ℕ) (hN : 19 ≤ N) : 125 * (N + 2) ^ 3 ≤ 4 ^ (N - 1) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    have h1 : 4 ^ (N + 1 - 1) = 4 * 4 ^ (N - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h1]
    have h2 : 125 * (N + 1 + 2) ^ 3 ≤ 4 * (125 * (N + 2) ^ 3) := by
      nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]
    omega

omit [Fintype V] [DecidableEq V] in
lemma levels' {r : ℕ} (hr : 100 ≤ r) : ∃ N : ℕ, 5 * (N + 2) ≤ r ∧ (r : ℝ) ^ 3 ≤ 4 ^ N := by
  refine ⟨Nat.clog 4 (r ^ 3), ?_, ?_⟩
  · by_contra hc
    rw [not_le] at hc
    have h1 := pow_big' (Nat.clog 4 (r ^ 3)) (by omega)
    have h2 := Nat.pow_pred_clog_lt_self (b := 4) (x := r ^ 3) (by norm_num)
      (Nat.one_lt_pow (by norm_num) (by omega))
    rw [Nat.pred_eq_sub_one] at h2
    have h3 := Nat.pow_le_pow_left hc.le 3
    rw [mul_pow] at h3
    omega
  · exact_mod_cast Nat.le_pow_clog (b := 4) (by norm_num) (r ^ 3)

/-- **Theorem.** A graph on `n` vertices without closed walks of odd length at most `2 r + 1`
has a signless Laplacian whose smallest eigenvalue `q` satisfies `q r ^ 3 ≤ 10 ^ 6 n`. -/
theorem odd_girth_signless [DecidableRel G.Adj]
    (hQ : (diagonal (fun v => (G.degree v : ℝ)) + G.adjMatrix ℝ).IsHermitian)
    (h : 0 < Fintype.card V) (h' : Fintype.card V - 1 < Fintype.card V) (r : ℕ)
    (hG : ∀ (v : V) (w : G.Walk v v), Odd w.length → 2 * r + 1 < w.length) :
    hQ.eigenvalues₀ ⟨Fintype.card V - 1, h'⟩ * r ^ 3 ≤ 10 ^ 6 * Fintype.card V := by
  have hb := form_bot hQ h'
  set q := hQ.eigenvalues₀ ⟨Fintype.card V - 1, h'⟩
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have n0 : 0 < n := Nat.cast_pos.2 h
  obtain ⟨v⟩ := Fintype.card_pos_iff.1 h
  have hdeg : q ≤ G.degree v := by
    have := hb (Pi.single v 1)
    simpa [add_mulVec, SimpleGraph.adjMatrix_apply] using this
  have hdn : (G.degree v : ℝ) ≤ n := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Nat.cast_le.2 (card_le_univ _)
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  by_cases hq : 0 < q
  swap
  · have : q * r ^ 3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hq) (by positivity)
    linarith
  by_cases hr : 100 ≤ r
  swap
  · have h3 : (r : ℝ) ^ 3 ≤ 10 ^ 6 := by
      have : (r : ℝ) ≤ 10 ^ 2 := by exact_mod_cast (by omega : r ≤ 10 ^ 2)
      calc (r : ℝ) ^ 3 ≤ (10 ^ 2) ^ 3 := pow_le_pow_left₀ r0 this 3
        _ = _ := by norm_num
    calc q * (r : ℝ) ^ 3 ≤ n * 10 ^ 6 := mul_le_mul (by linarith) h3 (by positivity) n0.le
      _ = _ := by ring
  obtain ⟨N, N1, N2⟩ := levels' hr
  let m : ℕ → ℝ := fun ρ => #(Wl G {v} (ρ + 1)) / n
  have m1 : ∀ ρ, m ρ ≤ 1 := fun ρ => by
    simp only [m]; rw [div_le_one n0]; exact Nat.cast_le.2 (card_le_univ _)
  by_cases hs : (1 / 4 : ℝ) ^ N ≤ m 1
  swap
  · have h1 : (G.degree v : ℝ) ≤ #(Wl G {v} (1 + 1)) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Nat.cast_le.2 (card_le_card fun u hu => ?_)
      rw [SimpleGraph.mem_neighborFinset] at hu
      exact (mem_ball G).2 ⟨hu.toWalk, by simp⟩
    have h2 : (#(Wl G {v} (1 + 1)) : ℝ) < (1 / 4 : ℝ) ^ N * n := (div_lt_iff₀ n0).1 (not_le.1 hs)
    have h3 : (1 / 4 : ℝ) ^ N * r ^ 3 ≤ 1 := by
      calc _ ≤ (1 / 4 : ℝ) ^ N * 4 ^ N := mul_le_mul_of_nonneg_left N2 (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    calc q * (r : ℝ) ^ 3 ≤ ((1 / 4 : ℝ) ^ N * n) * r ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((1 / 4 : ℝ) ^ N * r ^ 3) * n := by ring
      _ ≤ 1 * n := mul_le_mul_of_nonneg_right h3 n0.le
      _ ≤ _ := by linarith
  have r1 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let s : ℕ → ℕ := fun L => ⌈(r : ℝ) / 5 * (3 / 4) ^ L⌉₊
  obtain ⟨ρ, L, a1, a2, a3, a4, a5⟩ := descend m m1 s N 1 hs
  have s1 : (r : ℝ) / 5 * (3 / 4) ^ L ≤ s L := Nat.le_ceil _
  have s2 : ∀ L, (s L : ℝ) ≤ (r : ℝ) / 5 * (3 / 4) ^ L + 1 := fun L =>
    (Nat.ceil_lt_add_one (by positivity)).le
  have s3 : 0 < s L := Nat.ceil_pos.2 (by positivity)
  have geo : ∑ j ∈ range (N + 1), (3 / 4 : ℝ) ^ j ≤ 4 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0 : ℝ) ≤ (3 / 4) ^ (N + 1) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]; linarith
  have room : 1 + ∑ j ∈ range (N + 1), s j ≤ r := by
    have e1 : (1 : ℝ) + ∑ j ∈ range (N + 1), (s j : ℝ) ≤ r := by
      have e2 : ∑ j ∈ range (N + 1), (s j : ℝ)
          ≤ ∑ j ∈ range (N + 1), ((r : ℝ) / 5 * (3 / 4) ^ j + 1) := sum_le_sum fun j _ => s2 j
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at e2
      have e3 := mul_le_mul_of_nonneg_left geo (by positivity : 0 ≤ (r : ℝ) / 5)
      have e4 : (5 : ℝ) * (N + 2) ≤ r := by exact_mod_cast N1
      push_cast at e2
      linarith
    exact_mod_cast e1
  have hL : ρ + s L ≤ r := by
    rw [sum_range_succ] at a5; omega
  set K := Wl G {v} (ρ + 1) with hK
  have UW : Wl G K (s L + 1) ⊆ Wl G {v} (ρ + s L + 1) := Wl_ball G (le_refl K)
  have sub : Wl G K (s L + 1) ⊆ Wl G {v} (r + 1) := UW.trans (Wl_mono G _ (by omega))
  obtain ⟨e, e1, e2⟩ := exists_sign G hG v
  have t := test_bound_signless G hb hq.le K s3 e e1 fun x y hx hy => e2 x y (sub hx) (sub hy)
  set k : ℝ := (#K : ℝ)
  have mk : m ρ = k / n := rfl
  have k0 : 0 < k := by
    rw [mk] at a2; exact (div_pos_iff_of_pos_right n0).1 a2
  have u1 : (#(Wl G K (s L + 1)) : ℝ) ≤ 4 * k := by
    have h1 : (#(Wl G K (s L + 1)) : ℝ) ≤ #(Wl G {v} (ρ + s L + 1)) :=
      Nat.cast_le.2 (card_le_card UW)
    have h2 : (#(Wl G {v} (ρ + s L + 1)) : ℝ) / n ≤ 4 * (k / n) := a4
    rw [← mul_div_assoc] at h2
    exact h1.trans ((div_le_div_iff_of_pos_right n0).1 h2)
  have u2 : k ≤ 4 * (1 / 4 : ℝ) ^ L * n := by
    rw [mk] at a3; exact (div_le_iff₀ n0).1 a3
  have t1 : q * s L ^ 3 ≤ 2000 * k := by
    have h1 := mul_le_mul u1 u1 (Nat.cast_nonneg _) (by positivity)
    have h2 : k * (q * s L ^ 3) ≤ k * (2000 * k) := by linarith
    exact le_of_mul_le_mul_left h2 k0
  have t2 : q * ((r : ℝ) / 5 * (3 / 4) ^ L) ^ 3 ≤ 8000 * (1 / 4 : ℝ) ^ L * n := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) s1 3) hq.le
    linarith
  have t3 : (1 / 4 : ℝ) ^ L ≤ ((3 / 4) ^ L) ^ 3 := by
    rw [← pow_mul, mul_comm L 3, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) L
  have c0 : (0 : ℝ) < ((3 / 4) ^ L) ^ 3 := by positivity
  have t4 : ((3 / 4 : ℝ) ^ L) ^ 3 * (q * r ^ 3) ≤ ((3 / 4) ^ L) ^ 3 * (10 ^ 6 * n) := by
    calc ((3 / 4 : ℝ) ^ L) ^ 3 * (q * r ^ 3) = 125 * (q * ((r : ℝ) / 5 * (3 / 4) ^ L) ^ 3) := by ring
      _ ≤ 125 * (8000 * (1 / 4 : ℝ) ^ L * n) := by linarith
      _ ≤ 125 * (8000 * ((3 / 4) ^ L) ^ 3 * n) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left t4 c0

end EigenvaluePairs

#print axioms EigenvaluePairs.odd_girth_bound
#print axioms EigenvaluePairs.odd_girth_signless
