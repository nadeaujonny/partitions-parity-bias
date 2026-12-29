import DegreeBound

/-!
# The extremal graphs

Lower bound of Theorem 1 of the note `resistance-connectivity-degree.pdf` (general case): a chain of
`n + 1` cliques of order `δ + 1` with one vertex between consecutive cliques has minimum degree at
least `δ`, edge-connectivity at least `λ`, and two vertices with resistance at least
`n (1 / λ + 1 / max λ (δ - λ))`.
-/

open Finset SimpleGraph Matrix

namespace DegreeBound

open ResistanceBound

section Dirichlet

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Dirichlet's principle: `(g x - g y)² ≤ E(g) R`. -/
lemma sq_le_energy_mul {x y : V} {f : V → ℝ} (hf : IsUnitPotential G x y f) (g : V → ℝ) :
    (g x - g y) ^ 2 ≤ energy G g * (f x - f y) := by
  have pair : ∀ g : V → ℝ, ∑ u, g u * (G.lapMatrix ℝ *ᵥ f) u = g x - g y := fun g => by
    rw [hf]
    have := dotProduct_sub g (Pi.single x 1) (Pi.single y 1)
    simp only [dotProduct_single, mul_one] at this
    exact this
  have h1 : (∑ u, ∑ v, if G.Adj u v then (g u - g v) * (f u - f v) else 0) = 2 * (g x - g y) := by
    have := sum_mul_lap (G := G) f g
    rw [pair g] at this; linarith
  have h2 : (∑ u, ∑ v, if G.Adj u v then (f u - f v) * (f u - f v) else 0) = 2 * (f x - f y) := by
    have := sum_mul_lap (G := G) f f
    rw [pair f] at this; linarith
  have key : ∀ t : ℝ, 0 ≤ energy G g * (t * t) + (-2 * (g x - g y)) * t + (f x - f y) := by
    intro t
    have h3 : 0 ≤ ∑ u, ∑ v, if G.Adj u v then ((f u - f v) - t * (g u - g v)) ^ 2 else 0 :=
      sum_nonneg fun u _ => sum_nonneg fun v _ => by split_ifs <;> positivity
    have h4 : ∑ u, ∑ v, (if G.Adj u v then ((f u - f v) - t * (g u - g v)) ^ 2 else 0)
        = ∑ u, ∑ v, (if G.Adj u v then (f u - f v) * (f u - f v) else 0)
          - 2 * t * ∑ u, ∑ v, (if G.Adj u v then (g u - g v) * (f u - f v) else 0)
          + t ^ 2 * ∑ u, ∑ v, (if G.Adj u v then (g u - g v) ^ 2 else 0) := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [h4, h1, h2] at h3
    unfold energy; nlinarith
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

end Dirichlet

/-! ### Edge-connectivity from cuts -/

/-- If every nontrivial set `C` has at least `k` edges (given as an injective family) to its
complement, the graph is `k`-edge-connected. -/
lemma isEdgeConnected_of_cuts {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : ∀ C : Set V, C.Nonempty → Cᶜ.Nonempty →
      ∃ e : Fin k → Sym2 V, Function.Injective e ∧
        ∀ i, ∃ u v, e i = s(u, v) ∧ G.Adj u v ∧ u ∈ C ∧ v ∉ C) :
    G.IsEdgeConnected k := by
  intro x y s hs
  by_contra hxy
  obtain ⟨e, he, hcut⟩ := h {v | (G.deleteEdges s).Reachable x v} ⟨x, Reachable.refl _⟩ ⟨y, hxy⟩
  have hsub : Set.range e ⊆ s := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨u, v, huv, hadj, hu, hv⟩ := hcut i
    by_contra hns
    refine hv ?_
    have hu' : (G.deleteEdges s).Reachable x u := hu
    refine hu'.trans (Adj.reachable ?_)
    rw [deleteEdges_adj]
    exact ⟨hadj, by rwa [← huv]⟩
  have h1 := Set.encard_le_encard hsub
  have h2 : (Set.range e).encard = k := by
    rw [← Set.image_univ, he.encard_image, Set.encard_univ]; simp
  rw [h2] at h1
  exact absurd hs (not_lt.2 h1)

/-! ### The chain of cliques -/

/-- Vertices: `n + 1` cliques of order `δ + 1`, and `n` single vertices. -/
abbrev Vtx (n δ : ℕ) := (Fin (n + 1) × Fin (δ + 1)) ⊕ Fin n

/-- `inr j` is joined to the first `m` vertices of clique `j` and to the first `lam` vertices of
clique `j + 1`. -/
def link (n δ lam m : ℕ) (j : Fin n) (p : Fin (n + 1) × Fin (δ + 1)) : Prop :=
  (p.1.val = j.val ∧ p.2.val < m) ∨ (p.1.val = j.val + 1 ∧ p.2.val < lam)

instance (n δ lam m : ℕ) (j : Fin n) (p : Fin (n + 1) × Fin (δ + 1)) :
    Decidable (link n δ lam m j p) := by unfold link; infer_instance

/-- The chain of cliques. -/
def chain (n δ lam m : ℕ) : SimpleGraph (Vtx n δ) where
  Adj
    | .inl p, .inl q => p.1 = q.1 ∧ p.2 ≠ q.2
    | .inl p, .inr j => link n δ lam m j p
    | .inr j, .inl p => link n δ lam m j p
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (p | i) (q | j) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (p | i) h
    · exact h.2 rfl
    · exact h⟩

instance (n δ lam m : ℕ) : DecidableRel (chain n δ lam m).Adj := by
  rintro (p | i) (q | j) <;> unfold chain <;> infer_instance

variable {n δ lam m : ℕ}

lemma chain_connected (hl : lam ≤ m) (hm : m ≤ δ) (hlδ : lam ≤ δ) :
    (chain n δ lam m).IsEdgeConnected lam := by
  refine isEdgeConnected_of_cuts fun C hC hC' => ?_
  by_cases hsplit : ∃ (i : Fin (n + 1)) (a b : Fin (δ + 1)), Sum.inl (i, a) ∈ C ∧ Sum.inl (i, b) ∉ C
  · -- a clique is split: `δ` edges
    obtain ⟨i, a, b, ha, hb⟩ := hsplit
    have hab : a ≠ b := by rintro rfl; exact hb ha
    classical
    -- the vertices other than `a`
    let c : Fin lam → Fin (δ + 1) := fun t => a.succAbove ⟨t.val, t.isLt.trans_le hlδ⟩
    have hca : ∀ t, c t ≠ a := fun t => Fin.succAbove_ne _ _
    have hcinj : Function.Injective c := fun t t' h => by
      have := Fin.succAbove_right_injective h
      exact Fin.ext (Fin.mk.inj_iff.1 this)
    let e : Fin lam → Sym2 (Vtx n δ) := fun t =>
      if Sum.inl (i, c t) ∈ C then s(Sum.inl (i, c t), Sum.inl (i, b))
      else s(Sum.inl (i, a), Sum.inl (i, c t))
    refine ⟨e, fun t t' h => hcinj ?_, fun t => ?_⟩
    · simp only [e] at h
      by_cases h1 : (Sum.inl (i, c t) : Vtx n δ) ∈ C <;>
        by_cases h2 : (Sum.inl (i, c t') : Vtx n δ) ∈ C <;>
        simp only [h1, h2, if_true, if_false, Sym2.eq_iff, Sum.inl.injEq, Prod.mk.injEq,
          true_and] at h
      · rcases h with h | h
        · first | exact h | exact h.1
        · exact h.1.trans h.2
      · rcases h with h | h
        · exact absurd h.1 (hca t)
        · exact absurd h1 (by rw [h.1]; exact h2)
      · rcases h with h | h
        · exact absurd h.1.symm (hca t')
        · exact absurd h2 (by rw [← h.2]; exact h1)
      · rcases h with h | h
        · first | exact h | exact h.2
        · exact absurd h.1.symm (hca t')
    · by_cases h1 : (Sum.inl (i, c t) : Vtx n δ) ∈ C
      · refine ⟨_, _, by simp only [e, h1, if_true], ?_, h1, hb⟩
        exact ⟨rfl, fun h => hb (by have h' : c t = b := h; rwa [← h'])⟩
      · refine ⟨_, _, by simp only [e, h1, if_false], ?_, ha, h1⟩
        exact ⟨rfl, (hca t).symm⟩
  · -- no clique is split
    push Not at hsplit
    have hsame : ∀ (i : Fin (n + 1)) (a b : Fin (δ + 1)),
        (Sum.inl (i, a) : Vtx n δ) ∈ C ↔ (Sum.inl (i, b) : Vtx n δ) ∈ C := fun i a b =>
      ⟨hsplit i a b, hsplit i b a⟩
    -- a single vertex on the other side than one of its cliques
    have hex : ∃ (j : Fin n) (i : Fin (n + 1)), (i.val = j.val ∨ i.val = j.val + 1) ∧
        ¬ ((Sum.inr j : Vtx n δ) ∈ C ↔ (Sum.inl (i, 0) : Vtx n δ) ∈ C) := by
      by_contra hno
      push Not at hno
      have h1 : ∀ k (hk : k < n + 1), (Sum.inl (⟨k, hk⟩, 0) : Vtx n δ) ∈ C ↔
          (Sum.inl (0, 0) : Vtx n δ) ∈ C := by
        intro k
        induction k with
        | zero => intro _; exact Iff.rfl
        | succ k ih =>
          intro hk
          have a1 := hno ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Or.inr rfl)
          have a2 := hno ⟨k, by omega⟩ ⟨k, by omega⟩ (Or.inl rfl)
          exact a1.symm.trans (a2.trans (ih _))
      have h2 : ∀ v : Vtx n δ, v ∈ C ↔ (Sum.inl (0, 0) : Vtx n δ) ∈ C := by
        rintro (⟨i, a⟩ | j)
        · exact (hsame i a 0).trans (h1 i.val i.isLt)
        · exact (hno j ⟨j.val, by omega⟩ (Or.inl rfl)).trans (h1 _ _)
      obtain ⟨u, hu⟩ := hC
      obtain ⟨v, hv⟩ := hC'
      exact hv ((h2 v).2 ((h2 u).1 hu))
    obtain ⟨j, i, hij, hne⟩ := hex
    let q : Fin lam → Vtx n δ := fun t => Sum.inl (i, ⟨t.val, by omega⟩)
    have hq : Function.Injective q := fun t t' h => by
      simp only [q, Sum.inl.injEq, Prod.mk.injEq, true_and, Fin.mk.injEq] at h
      exact Fin.ext h
    have hadj : ∀ t, (chain n δ lam m).Adj (Sum.inr j) (q t) := fun t => by
      rcases hij with h | h
      · exact Or.inl ⟨h, t.isLt.trans_le hl⟩
      · exact Or.inr ⟨h, t.isLt⟩
    have hqC : ∀ t, q t ∈ C ↔ (Sum.inl (i, 0) : Vtx n δ) ∈ C := fun t => hsame i _ 0
    refine ⟨fun t => s(Sum.inr j, q t), fun t t' h => hq ?_, fun t => ?_⟩
    · rcases Sym2.eq_iff.1 h with h | h
      · exact h.2
      · simp [q] at h
    · by_cases hj : (Sum.inr j : Vtx n δ) ∈ C
      · exact ⟨_, _, rfl, hadj t, hj, fun h => hne ⟨fun _ => (hqC t).1 h, fun _ => hj⟩⟩
      · refine ⟨_, _, Sym2.eq_swap, (hadj t).symm, ?_, hj⟩
        by_contra h
        exact hne ⟨fun h' => absurd h' hj, fun h' => absurd ((hqC t).2 h') h⟩

lemma card_lt (k N : ℕ) (h : k ≤ N) : (univ.filter fun a : Fin N => a.val < k).card = k := by
  rw [Fin.card_filter_val_lt]; exact min_eq_right h

lemma chain_degree (hm : m ≤ δ) (hlδ : lam ≤ δ) (hsum : δ ≤ m + lam) (v : Vtx n δ) :
    δ ≤ (chain n δ lam m).degree v := by
  rw [← card_neighborFinset_eq_degree]
  rcases v with ⟨i, a⟩ | j
  · have : (univ.filter fun b : Fin (δ + 1) => b ≠ a).card = δ := by
      rw [filter_ne', card_erase_of_mem (mem_univ _)]; simp
    refine this.symm.le.trans ?_
    refine card_le_card_of_injOn (fun b => (Sum.inl (i, b) : Vtx n δ)) (fun b hb => ?_)
      fun b _ b' _ h => by simpa using h
    rw [mem_coe, mem_neighborFinset]
    exact ⟨rfl, fun h => (mem_filter.1 hb).2 h.symm⟩
  · let A : Finset (Vtx n δ) := (univ.filter fun a : Fin (δ + 1) => a.val < m).image
      fun a => Sum.inl (⟨j.val, by omega⟩, a)
    let B : Finset (Vtx n δ) := (univ.filter fun a : Fin (δ + 1) => a.val < lam).image
      fun a => Sum.inl (⟨j.val + 1, by omega⟩, a)
    have hA : A.card = m := by
      rw [card_image_of_injective _ fun b b' h => by simpa using h]
      exact card_lt m (δ + 1) (by omega)
    have hB : B.card = lam := by
      rw [card_image_of_injective _ fun b b' h => by simpa using h]
      exact card_lt lam (δ + 1) (by omega)
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨b, -, rfl⟩ := mem_image.1 hv
      obtain ⟨b', -, h⟩ := mem_image.1 hv'
      simp at h
    have hsub : A ∪ B ⊆ (chain n δ lam m).neighborFinset (Sum.inr j) := by
      intro v hv
      rw [mem_neighborFinset]
      rcases mem_union.1 hv with h | h
      · obtain ⟨b, hb, rfl⟩ := mem_image.1 h
        exact Or.inl ⟨rfl, (mem_filter.1 hb).2⟩
      · obtain ⟨b, hb, rfl⟩ := mem_image.1 h
        exact Or.inr ⟨rfl, (mem_filter.1 hb).2⟩
    calc δ ≤ m + lam := hsum
      _ = (A ∪ B).card := by rw [card_union_of_disjoint hAB, hA, hB]
      _ ≤ _ := card_le_card hsub

/-- Test function: `i` on clique `i` and `j + lam / (m + lam)` at the vertex after clique `j`. -/
noncomputable def test (n δ : ℕ) (c : ℝ) : Vtx n δ → ℝ
  | .inl p => p.1.val
  | .inr j => j.val + c

lemma chain_energy (hm : m ≤ δ) (hlδ : lam ≤ δ) (c : ℝ) :
    energy (chain n δ lam m) (test n δ c) = n * (m * c ^ 2 + lam * (1 - c) ^ 2) := by
  have hsingle : ∀ j : Fin n, ∑ p : Fin (n + 1) × Fin (δ + 1),
      (if link n δ lam m j p then ((j.val : ℝ) + c - p.1.val) ^ 2 else 0)
        = m * c ^ 2 + lam * (1 - c) ^ 2 := by
    intro j
    have h1 : ∀ p : Fin (n + 1) × Fin (δ + 1),
        (if link n δ lam m j p then ((j.val : ℝ) + c - p.1.val) ^ 2 else 0)
          = (if p.1 = (⟨j.val, by omega⟩ : Fin (n + 1)) then
              (if p.2.val < m then c ^ 2 else 0) else 0)
            + (if p.1 = (⟨j.val + 1, by omega⟩ : Fin (n + 1)) then
              (if p.2.val < lam then (1 - c) ^ 2 else 0) else 0) := by
      rintro ⟨i, a⟩
      simp only [link, Fin.ext_iff]
      by_cases h1 : i.val = j.val
      · have h2 : ¬ i.val = j.val + 1 := by omega
        simp only [h1, h2, true_and, false_and, or_false, if_true, if_false, add_zero]
        by_cases h3 : a.val < m
        · simp [h3]
        · simp [h3]
      · by_cases h2 : i.val = j.val + 1
        · simp only [h2]
          by_cases h3 : a.val < lam
          · simp [h3]; ring
          · simp [h3]
        · simp [h1, h2]
    rw [sum_congr rfl fun p _ => h1 p, sum_add_distrib, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true]
    rw [← sum_filter, ← sum_filter, sum_const, sum_const, card_lt m _ (by omega),
      card_lt lam _ (by omega), nsmul_eq_mul, nsmul_eq_mul]
  unfold energy
  rw [Fintype.sum_sum_type]
  have h1 : ∑ p : Fin (n + 1) × Fin (δ + 1), ∑ v : Vtx n δ,
      (if (chain n δ lam m).Adj (Sum.inl p) v then
        (test n δ c (Sum.inl p) - test n δ c v) ^ 2 else 0)
        = n * (m * c ^ 2 + lam * (1 - c) ^ 2) := by
    have : ∀ p : Fin (n + 1) × Fin (δ + 1), ∑ v : Vtx n δ,
        (if (chain n δ lam m).Adj (Sum.inl p) v then
          (test n δ c (Sum.inl p) - test n δ c v) ^ 2 else 0)
        = ∑ j : Fin n, if link n δ lam m j p then ((j.val : ℝ) + c - p.1.val) ^ 2 else 0 := by
      intro p
      rw [Fintype.sum_sum_type]
      have z : ∑ q : Fin (n + 1) × Fin (δ + 1),
          (if (chain n δ lam m).Adj (Sum.inl p) (Sum.inl q) then
            (test n δ c (Sum.inl p) - test n δ c (Sum.inl q)) ^ 2 else 0) = 0 := by
        refine sum_eq_zero fun q _ => ?_
        split_ifs with h
        · have h' : p.1 = q.1 := h.1
          simp [test, h']
        · rfl
      rw [z, zero_add]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : link n δ lam m j p
      · have h' : (chain n δ lam m).Adj (Sum.inl p) (Sum.inr j) := h
        rw [if_pos h, if_pos h']; simp only [test]; ring
      · have h' : ¬ (chain n δ lam m).Adj (Sum.inl p) (Sum.inr j) := h
        rw [if_neg h, if_neg h']
    rw [sum_congr rfl fun p _ => this p, sum_comm, sum_congr rfl fun j _ => hsingle j]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ j : Fin n, ∑ v : Vtx n δ,
      (if (chain n δ lam m).Adj (Sum.inr j) v then
        (test n δ c (Sum.inr j) - test n δ c v) ^ 2 else 0)
        = n * (m * c ^ 2 + lam * (1 - c) ^ 2) := by
    have : ∀ j : Fin n, ∑ v : Vtx n δ,
        (if (chain n δ lam m).Adj (Sum.inr j) v then
          (test n δ c (Sum.inr j) - test n δ c v) ^ 2 else 0)
        = m * c ^ 2 + lam * (1 - c) ^ 2 := by
      intro j
      rw [Fintype.sum_sum_type, ← hsingle j]
      have z : ∑ i : Fin n, (if (chain n δ lam m).Adj (Sum.inr j) (Sum.inr i) then
          (test n δ c (Sum.inr j) - test n δ c (Sum.inr i)) ^ 2 else 0) = 0 :=
        sum_eq_zero fun i _ => if_neg fun h => h
      rw [z, add_zero]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : link n δ lam m j p
      · have h' : (chain n δ lam m).Adj (Sum.inr j) (Sum.inl p) := h
        rw [if_pos h, if_pos h']; simp only [test]
      · have h' : ¬ (chain n δ lam m).Adj (Sum.inr j) (Sum.inl p) := h
        rw [if_neg h, if_neg h']
    rw [sum_congr rfl fun j _ => this j]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, h2]; ring

/-- **Lower bound of Theorem 1 of the note.** For `1 ≤ λ ≤ δ` and every `n` there is a simple graph
with `(n + 1) (δ + 1) + n` vertices, minimum degree at least `δ` and edge-connectivity at least `λ`
in which two vertices have resistance at least `n (1 / λ + 1 / max λ (δ - λ))`. -/
theorem exists_large_resistance (n δ lam : ℕ) (h1 : 1 ≤ lam) (h2 : lam ≤ δ) :
    ∃ (G : SimpleGraph (Vtx n δ)) (_ : DecidableRel G.Adj), G.IsEdgeConnected lam ∧
      (∀ v, δ ≤ G.degree v) ∧
      Fintype.card (Vtx n δ) = (n + 1) * (δ + 1) + n ∧
      ∃ x y, (n : ℝ) * (1 / lam + 1 / max (lam : ℝ) (δ - lam)) ≤ effectiveResistance G x y := by
  let m := max lam (δ - lam)
  have hlm : lam ≤ m := le_max_left _ _
  have hm : m ≤ δ := max_le h2 (Nat.sub_le _ _)
  have hsum : δ ≤ m + lam := by have : δ - lam ≤ m := le_max_right _ _; omega
  have hcon : (chain n δ lam m).IsEdgeConnected lam := chain_connected hlm hm h2
  refine ⟨chain n δ lam m, inferInstance, hcon, chain_degree hm h2 hsum, by simp, Sum.inl (Fin.last n, 0), Sum.inl (0, 0), ?_⟩
  have : Nonempty (Vtx n δ) := ⟨Sum.inl (0, 0)⟩
  have hconn := hcon.connected (by omega)
  obtain ⟨f, hf⟩ := exists_isUnitPotential hconn (Sum.inl (Fin.last n, 0)) (Sum.inl (0, 0))
  rw [effectiveResistance_eq hconn hf]
  have hl0 : (0 : ℝ) < lam := by exact_mod_cast h1
  have hm0 : (0 : ℝ) < m := hl0.trans_le (by exact_mod_cast hlm)
  have hmr : max (lam : ℝ) (δ - lam) = m := by
    simp only [m]; rw [Nat.cast_max, Nat.cast_sub h2]
  rw [hmr]
  have key := sq_le_energy_mul hf (test n δ (lam / (m + lam)))
  rw [chain_energy hm h2] at key
  have e1 : (m : ℝ) * (lam / (m + lam)) ^ 2 + lam * (1 - lam / (m + lam)) ^ 2
      = m * lam / (m + lam) := by field_simp; ring
  have e2 : test n δ ((lam : ℝ) / (m + lam)) (Sum.inl (Fin.last n, 0))
      - test n δ ((lam : ℝ) / (m + lam)) (Sum.inl (0, 0)) = n := by simp [test]
  rw [e1, e2] at key
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : (Fin.last 0) = (0 : Fin 1) := rfl
    simp [this]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e3 : (n : ℝ) * (1 / lam + 1 / m) = n * (m + lam) / (m * lam) := by field_simp
  rw [e3, div_le_iff₀ (by positivity)]
  have e4 : (n : ℝ) * (m * lam / (m + lam)) * (f (Sum.inl (Fin.last n, 0)) - f (Sum.inl (0, 0)))
      = n * ((f (Sum.inl (Fin.last n, 0)) - f (Sum.inl (0, 0))) * (m * lam)) / (m + lam) := by ring
  rw [e4, le_div_iff₀ (by positivity)] at key
  refine le_of_mul_le_mul_left ?_ hn0
  calc (n : ℝ) * (n * (m + lam)) = n ^ 2 * (m + lam) := by ring
    _ ≤ _ := key

end DegreeBound

#print axioms DegreeBound.exists_large_resistance
