import CliqueFree
import DegreeSharp
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Extremal graphs for the clique-free bound

A chain of `n + 1` complete `r`-partite graphs with parts of order `q`, `δ ≤ (r - 1) q`, and one
vertex between consecutive ones. It is `K_(r+1)`-free, has minimum degree at least `δ` and
edge-connectivity at least `λ`, and two of its vertices have resistance at least
`n (1 / λ + 1 / max λ (δ - λ))`. With `q = ⌈δ / (r - 1)⌉` this shows that the constant
`(r - 1) / r` in `effectiveResistance_le_cliqueFree` is best possible.
-/

open Finset SimpleGraph Matrix

namespace CliqueFreeBound

open ResistanceBound DegreeBound

/-! ### Complete multipartite graphs -/

/-- Complete `r`-partite graph with parts of order `q`. -/
def turan (r q : ℕ) : SimpleGraph (Fin r × Fin q) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (r q : ℕ) : DecidableRel (turan r q).Adj := fun u v => by unfold turan; infer_instance

lemma card_ne (r q : ℕ) (a : Fin r) :
    Fintype.card {w : Fin r × Fin q // w.1 ≠ a} = (r - 1) * q := by
  rw [Fintype.card_subtype]
  have : (univ.filter fun w : Fin r × Fin q => w.1 ≠ a) = (univ.erase a) ×ˢ univ := by
    ext w; simp
  rw [this, card_product, card_erase_of_mem (mem_univ _)]; simp

open Classical in
/-- The cut edge that belongs to the neighbour `w` of `u`: the first edge that leaves `C` on the path
`u, w, v` or `u, w, w', v`. -/
noncomputable def cutEdge {r q : ℕ} (C : Set (Fin r × Fin q)) (u v w : Fin r × Fin q) :
    (Fin r × Fin q) × (Fin r × Fin q) :=
  if w ∉ C then (u, w)
  else if w.1 ≠ v.1 then (w, v)
  else if (u.1, Equiv.swap u.2 v.2 w.2) ∈ C then ((u.1, Equiv.swap u.2 v.2 w.2), v)
  else (w, (u.1, Equiv.swap u.2 v.2 w.2))

lemma swap_ne {r q : ℕ} {u v w : Fin r × Fin q} (h1 : w.1 = v.1) (h2 : w ≠ v) :
    Equiv.swap u.2 v.2 w.2 ≠ u.2 := by
  intro h
  have h3 : w.2 = v.2 := by
    have := congrArg (Equiv.swap u.2 v.2) h
    simpa using this
  exact h2 (Prod.ext h1 h3)

open Classical in
lemma cutEdge_cases {r q : ℕ} (C : Set (Fin r × Fin q)) {u v w : Fin r × Fin q} (hv : v ∉ C) :
    (w ∉ C ∧ cutEdge C u v w = (u, w)) ∨
    (w ∈ C ∧ w.1 ≠ v.1 ∧ cutEdge C u v w = (w, v)) ∨
    (w.1 = v.1 ∧ w ≠ v ∧ (u.1, Equiv.swap u.2 v.2 w.2) ∈ C ∧
      cutEdge C u v w = ((u.1, Equiv.swap u.2 v.2 w.2), v)) ∨
    (w ∈ C ∧ w.1 = v.1 ∧ w ≠ v ∧ (u.1, Equiv.swap u.2 v.2 w.2) ∉ C ∧
      cutEdge C u v w = (w, (u.1, Equiv.swap u.2 v.2 w.2))) := by
  by_cases h1 : w ∈ C
  · have hwv : w ≠ v := fun h => hv (h ▸ h1)
    by_cases h2 : w.1 = v.1
    · by_cases h3 : (u.1, Equiv.swap u.2 v.2 w.2) ∈ C
      · exact Or.inr (Or.inr (Or.inl ⟨h2, hwv, h3, by simp [cutEdge, h1, h2, h3]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, hwv, h3, by simp [cutEdge, h1, h2, h3]⟩))
    · exact Or.inr (Or.inl ⟨h1, h2, by simp [cutEdge, h1, h2]⟩)
  · exact Or.inl ⟨h1, by simp [cutEdge, h1]⟩

/-- The complete `r`-partite graph with parts of order `q` is `(r - 1) q`-edge-connected. -/
lemma turan_connected {r q k : ℕ} (hk : k ≤ (r - 1) * q) : (turan r q).IsEdgeConnected k := by
  classical
  refine isEdgeConnected_of_cuts fun C ⟨u, hu⟩ ⟨v, hv⟩ => ?_
  have hv' : v ∉ C := hv
  obtain ⟨c⟩ : Nonempty (Fin k ↪ {w : Fin r × Fin q // w.1 ≠ u.1}) :=
    Function.Embedding.nonempty_of_card_le (by rw [card_ne, Fintype.card_fin]; exact hk)
  have hmem : ∀ w : Fin r × Fin q, w.1 ≠ u.1 →
      (turan r q).Adj (cutEdge C u v w).1 (cutEdge C u v w).2 ∧ (cutEdge C u v w).1 ∈ C ∧
        (cutEdge C u v w).2 ∉ C := by
    intro w hw
    rcases cutEdge_cases C (u := u) (w := w) hv' with
      ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, h3, e⟩ | ⟨h1, h2, h3, h4, e⟩ <;> rw [e]
    · exact ⟨hw.symm, hu, h1⟩
    · exact ⟨h2, h1, hv'⟩
    · exact ⟨fun h => hw (h1.trans h.symm), h3, hv'⟩
    · exact ⟨hw, h1, h4⟩
  have hinj : ∀ w w' : Fin r × Fin q, w.1 ≠ u.1 → w'.1 ≠ u.1 →
      cutEdge C u v w = cutEdge C u v w' → w = w' := by
    intro w w' hw hw' h
    rcases cutEdge_cases C (u := u) (w := w) hv' with
      ⟨a1, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, a3, e⟩ | ⟨a1, a2, a3, a4, e⟩ <;>
    rcases cutEdge_cases C (u := u) (w := w') hv' with
      ⟨b1, e'⟩ | ⟨b1, b2, e'⟩ | ⟨b1, b2, b3, e'⟩ | ⟨b1, b2, b3, b4, e'⟩ <;>
    rw [e, e'] at h <;> obtain ⟨x1, x2⟩ := Prod.mk.inj h
    · exact x2
    · exact absurd (congrArg Prod.fst x1).symm hw'
    · exact absurd (congrArg Prod.snd x1).symm (swap_ne b1 b2)
    · exact absurd (congrArg Prod.fst x1).symm hw'
    · exact absurd (congrArg Prod.fst x1) hw
    · exact x1
    · exact absurd (congrArg Prod.fst x1) hw
    · exact absurd (b2.trans (congrArg Prod.fst x2)) hw'
    · exact absurd (congrArg Prod.snd x1) (swap_ne a1 a2)
    · exact absurd (congrArg Prod.fst x1).symm hw'
    · exact Prod.ext (a1.trans b1.symm) ((Equiv.swap u.2 v.2).injective (congrArg Prod.snd x1))
    · exact absurd (congrArg Prod.fst x1).symm hw'
    · exact absurd (congrArg Prod.fst x1) hw
    · exact absurd (a2.trans (congrArg Prod.fst x2).symm) hw
    · exact absurd (congrArg Prod.fst x1) hw
    · exact x1
  refine ⟨fun i => s((cutEdge C u v (c i)).1, (cutEdge C u v (c i)).2), fun i j h => ?_,
    fun i => ⟨_, _, rfl, hmem _ (c i).2⟩⟩
  have hi := hmem _ (c i).2
  have hj := hmem _ (c j).2
  rcases Sym2.eq_iff.1 h with h | h
  · exact c.injective (Subtype.ext (hinj _ _ (c i).2 (c j).2 (Prod.ext h.1 h.2)))
  · exact absurd hi.2.1 (by rw [h.1]; exact hj.2.2)

/-! ### Chains of copies of a graph `H` -/

section Chain

variable {W : Type*} [Fintype W] [DecidableEq W] {δ : ℕ}

/-- Vertices: `n + 1` copies of `W`, and `n` single vertices. -/
abbrev HVtx (n : ℕ) (W : Type*) := (Fin (n + 1) × W) ⊕ Fin n

/-- `inr j` is joined to `g 0, …, g (m - 1)` in copy `j` and to `g 0, …, g (lam - 1)` in copy
`j + 1`. -/
def hlink (n lam m : ℕ) (g : Fin δ ↪ W) (j : Fin n) (p : Fin (n + 1) × W) : Prop :=
  (p.1.val = j.val ∧ ∃ t : Fin δ, t.val < m ∧ g t = p.2) ∨
    (p.1.val = j.val + 1 ∧ ∃ t : Fin δ, t.val < lam ∧ g t = p.2)

/-- The chain of copies of `H`. -/
def hchain (n lam m : ℕ) (H : SimpleGraph W) (g : Fin δ ↪ W) : SimpleGraph (HVtx n W) where
  Adj
    | .inl p, .inl q => p.1 = q.1 ∧ H.Adj p.2 q.2
    | .inl p, .inr j => hlink n lam m g j p
    | .inr j, .inl p => hlink n lam m g j p
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (p | i) (q | j) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (p | i) h
    · exact h.2.ne rfl
    · exact h⟩

variable {n lam m : ℕ} {H : SimpleGraph W} {g : Fin δ ↪ W}

omit [Fintype W] [DecidableEq W] in
lemma hchain_connected (hH : H.IsEdgeConnected lam) (h1 : 1 ≤ lam) (hl : lam ≤ m) (hlδ : lam ≤ δ) :
    (hchain n lam m H g).IsEdgeConnected lam := by
  intro x y s hs
  set D := (hchain n lam m H g).deleteEdges s with hD
  -- copies of `H` stay connected
  have hcopy : ∀ (i : Fin (n + 1)) (a b : W), D.Reachable (Sum.inl (i, a)) (Sum.inl (i, b)) := by
    intro i a b
    let φ : W → HVtx n W := fun a => Sum.inl (i, a)
    have hφ : Function.Injective φ := fun a b h => by simpa [φ] using h
    let s' : Set (Sym2 W) := {e | e.map φ ∈ s}
    have hs' : s'.encard < lam := by
      refine lt_of_le_of_lt ?_ hs
      rw [← (Sym2.map.injective hφ).encard_image s']
      exact Set.encard_le_encard (by rintro _ ⟨e, he, rfl⟩; exact he)
    have h := hH a b hs'
    let F : H.deleteEdges s' →g D := ⟨φ, fun {a b} hab => by
      rw [deleteEdges_adj] at hab
      rw [hD, deleteEdges_adj]
      exact ⟨⟨rfl, hab.1⟩, fun h => hab.2 (by simpa [s'] using h)⟩⟩
    exact h.map F
  -- the single vertices stay joined to both sides
  let a0 : W := g ⟨0, by omega⟩
  have hsingle : ∀ (j : Fin n) (i : Fin (n + 1)), (i.val = j.val ∨ i.val = j.val + 1) →
      D.Reachable (Sum.inr j) (Sum.inl (i, a0)) := by
    intro j i hij
    let q : Fin lam → HVtx n W := fun t => Sum.inl (i, g ⟨t.val, by omega⟩)
    have hadj : ∀ t, (hchain n lam m H g).Adj (Sum.inr j) (q t) := fun t => by
      rcases hij with h | h
      · exact Or.inl ⟨h, ⟨t.val, by omega⟩, t.isLt.trans_le hl, rfl⟩
      · exact Or.inr ⟨h, ⟨t.val, by omega⟩, t.isLt, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, s(Sum.inr j, q t) ∉ s := by
      by_contra hno
      push Not at hno
      have hinj : Function.Injective fun t => (s(Sum.inr j, q t) : Sym2 (HVtx n W)) := by
        intro t t' h
        rcases Sym2.eq_iff.1 h with h | h
        · have h2 : g ⟨t.val, by omega⟩ = g ⟨t'.val, by omega⟩ := by
            have := h.2; simp only [q, Sum.inl.injEq, Prod.mk.injEq, true_and] at this; exact this
          exact Fin.ext (Fin.mk.inj_iff.1 (g.injective h2))
        · simp [q] at h
      have h2 : (Set.range fun t => (s(Sum.inr j, q t) : Sym2 (HVtx n W))).encard = lam := by
        rw [← Set.image_univ, hinj.encard_image, Set.encard_univ]; simp
      have h3 : (Set.range fun t => (s(Sum.inr j, q t) : Sym2 (HVtx n W))).encard ≤ s.encard :=
        Set.encard_le_encard (by rintro _ ⟨t, rfl⟩; exact hno t)
      rw [h2] at h3
      exact absurd hs (not_lt.2 h3)
    have ha : D.Adj (Sum.inr j) (q t) := by
      rw [hD, deleteEdges_adj]; exact ⟨hadj t, ht⟩
    exact ha.reachable.trans (hcopy i _ a0)
  have hall : ∀ k (hk : k < n + 1), D.Reachable (Sum.inl (⟨0, by omega⟩, a0)) (Sum.inl (⟨k, hk⟩, a0)) := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.refl _
    | succ k ih =>
      intro hk
      exact ((ih (by omega)).trans (hsingle ⟨k, by omega⟩ ⟨k, by omega⟩ (Or.inl rfl)).symm).trans
        (hsingle ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Or.inr rfl))
  have hev : ∀ v : HVtx n W, D.Reachable (Sum.inl (⟨0, by omega⟩, a0)) v := by
    rintro (⟨i, a⟩ | j)
    · exact (hall i.val i.isLt).trans (hcopy _ _ _)
    · exact (hall j.val (by omega)).trans (hsingle j ⟨j.val, by omega⟩ (Or.inl rfl)).symm
  exact (hev x).symm.trans (hev y)

open Classical in
lemma card_g (k : ℕ) (hk : k ≤ δ) :
    (univ.filter fun w : W => ∃ t : Fin δ, t.val < k ∧ g t = w).card = k := by
  have : (univ.filter fun w : W => ∃ t : Fin δ, t.val < k ∧ g t = w)
      = (univ.filter fun t : Fin δ => t.val < k).map g := by
    ext w; simp
  rw [this, card_map]; exact card_lt k δ hk

open Classical in
lemma hchain_degree (hH : ∀ w, δ ≤ H.degree w) (hm : m ≤ δ) (hlδ : lam ≤ δ) (hsum : δ ≤ m + lam)
    (v : HVtx n W) : δ ≤ (hchain n lam m H g).degree v := by
  rw [← card_neighborFinset_eq_degree]
  rcases v with ⟨i, a⟩ | j
  · refine (hH a).trans ?_
    rw [← card_neighborFinset_eq_degree]
    refine card_le_card_of_injOn (fun b => (Sum.inl (i, b) : HVtx n W)) (fun b hb => ?_)
      fun b _ b' _ h => by simpa using h
    rw [mem_coe, mem_neighborFinset] at hb ⊢
    exact ⟨rfl, hb⟩
  · let A : Finset (HVtx n W) := (univ.filter fun w : W => ∃ t : Fin δ, t.val < m ∧ g t = w).image
      fun a => Sum.inl (⟨j.val, by omega⟩, a)
    let B : Finset (HVtx n W) := (univ.filter fun w : W => ∃ t : Fin δ, t.val < lam ∧ g t = w).image
      fun a => Sum.inl (⟨j.val + 1, by omega⟩, a)
    have hA : A.card = m := by
      rw [card_image_of_injective _ fun b b' h => by simpa using h]; exact card_g m hm
    have hB : B.card = lam := by
      rw [card_image_of_injective _ fun b b' h => by simpa using h]; exact card_g lam hlδ
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨b, -, rfl⟩ := mem_image.1 hv
      obtain ⟨b', -, h⟩ := mem_image.1 hv'
      simp at h
    have hsub : A ∪ B ⊆ (hchain n lam m H g).neighborFinset (Sum.inr j) := by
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

/-- Test function: `i` on copy `i` and `j + c` at the vertex after copy `j`. -/
noncomputable def htest (n : ℕ) (W : Type*) (c : ℝ) : HVtx n W → ℝ
  | .inl p => p.1.val
  | .inr j => j.val + c

open Classical in
lemma hchain_energy (hm : m ≤ δ) (hlδ : lam ≤ δ) (c : ℝ) :
    energy (hchain n lam m H g) (htest n W c) = n * (m * c ^ 2 + lam * (1 - c) ^ 2) := by
  have hsingle : ∀ j : Fin n, ∑ p : Fin (n + 1) × W,
      (if hlink n lam m g j p then ((j.val : ℝ) + c - p.1.val) ^ 2 else 0)
        = m * c ^ 2 + lam * (1 - c) ^ 2 := by
    intro j
    have h1 : ∀ p : Fin (n + 1) × W,
        (if hlink n lam m g j p then ((j.val : ℝ) + c - p.1.val) ^ 2 else 0)
          = (if p.1 = (⟨j.val, by omega⟩ : Fin (n + 1)) then
              (if ∃ t : Fin δ, t.val < m ∧ g t = p.2 then c ^ 2 else 0) else 0)
            + (if p.1 = (⟨j.val + 1, by omega⟩ : Fin (n + 1)) then
              (if ∃ t : Fin δ, t.val < lam ∧ g t = p.2 then (1 - c) ^ 2 else 0) else 0) := by
      rintro ⟨i, a⟩
      simp only [hlink, Fin.ext_iff]
      by_cases h1 : i.val = j.val
      · have h2 : ¬ (j.val = j.val + 1) := by omega
        simp only [h1, h2, true_and, false_and, or_false, if_true, if_false, add_zero]
        by_cases h3 : ∃ t : Fin δ, t.val < m ∧ g t = a
        · rw [if_pos h3, if_pos h3]; ring
        · rw [if_neg h3, if_neg h3]
      · by_cases h2 : i.val = j.val + 1
        · have h4 : ¬ (j.val + 1 = j.val) := by omega
          simp only [h2, h4, false_and, false_or, true_and, if_true, if_false, zero_add]
          by_cases h3 : ∃ t : Fin δ, t.val < lam ∧ g t = a
          · rw [if_pos h3, if_pos h3]; push_cast; ring
          · rw [if_neg h3, if_neg h3]
        · simp [h1, h2]
    rw [sum_congr rfl fun p _ => h1 p, sum_add_distrib, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true]
    rw [← sum_filter, ← sum_filter, sum_const, sum_const, card_g m hm,
      card_g lam hlδ, nsmul_eq_mul, nsmul_eq_mul]
  unfold energy
  rw [Fintype.sum_sum_type]
  have h1 : ∑ p : Fin (n + 1) × W, ∑ v : HVtx n W,
      (if (hchain n lam m H g).Adj (Sum.inl p) v then
        (htest n W c (Sum.inl p) - htest n W c v) ^ 2 else 0)
        = n * (m * c ^ 2 + lam * (1 - c) ^ 2) := by
    have : ∀ p : Fin (n + 1) × W, ∑ v : HVtx n W,
        (if (hchain n lam m H g).Adj (Sum.inl p) v then
          (htest n W c (Sum.inl p) - htest n W c v) ^ 2 else 0)
        = ∑ j : Fin n, if hlink n lam m g j p then ((j.val : ℝ) + c - p.1.val) ^ 2 else 0 := by
      intro p
      rw [Fintype.sum_sum_type]
      have z : ∑ q : Fin (n + 1) × W,
          (if (hchain n lam m H g).Adj (Sum.inl p) (Sum.inl q) then
            (htest n W c (Sum.inl p) - htest n W c (Sum.inl q)) ^ 2 else 0) = 0 := by
        refine sum_eq_zero fun q _ => ?_
        split_ifs with h
        · have h' : p.1 = q.1 := h.1
          simp [htest, h']
        · rfl
      rw [z, zero_add]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : hlink n lam m g j p
      · have h' : (hchain n lam m H g).Adj (Sum.inl p) (Sum.inr j) := h
        rw [if_pos h, if_pos h']; simp only [htest]; ring
      · have h' : ¬ (hchain n lam m H g).Adj (Sum.inl p) (Sum.inr j) := h
        rw [if_neg h, if_neg h']
    rw [sum_congr rfl fun p _ => this p, sum_comm, sum_congr rfl fun j _ => hsingle j]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ j : Fin n, ∑ v : HVtx n W,
      (if (hchain n lam m H g).Adj (Sum.inr j) v then
        (htest n W c (Sum.inr j) - htest n W c v) ^ 2 else 0)
        = n * (m * c ^ 2 + lam * (1 - c) ^ 2) := by
    have : ∀ j : Fin n, ∑ v : HVtx n W,
        (if (hchain n lam m H g).Adj (Sum.inr j) v then
          (htest n W c (Sum.inr j) - htest n W c v) ^ 2 else 0)
        = m * c ^ 2 + lam * (1 - c) ^ 2 := by
      intro j
      rw [Fintype.sum_sum_type, ← hsingle j]
      have z : ∑ i : Fin n, (if (hchain n lam m H g).Adj (Sum.inr j) (Sum.inr i) then
          (htest n W c (Sum.inr j) - htest n W c (Sum.inr i)) ^ 2 else 0) = 0 :=
        sum_eq_zero fun i _ => if_neg fun h => h
      rw [z, add_zero]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : hlink n lam m g j p
      · have h' : (hchain n lam m H g).Adj (Sum.inr j) (Sum.inl p) := h
        rw [if_pos h, if_pos h']; simp only [htest]
      · have h' : ¬ (hchain n lam m H g).Adj (Sum.inr j) (Sum.inl p) := h
        rw [if_neg h, if_neg h']
    rw [sum_congr rfl fun j _ => this j]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, h2]; ring

open Classical in
/-- A chain of copies of `H` has large resistance. -/
lemma hchain_resistance [Nonempty W] (hH : H.IsEdgeConnected lam) (h1 : 1 ≤ lam) (h2 : lam ≤ δ)
    (hm : m = max lam (δ - lam)) (a : W) :
    (n : ℝ) * (1 / lam + 1 / max (lam : ℝ) (δ - lam))
      ≤ effectiveResistance (hchain n lam m H g) (Sum.inl (Fin.last n, a)) (Sum.inl (0, a)) := by
  have hlm : lam ≤ m := by rw [hm]; exact le_max_left _ _
  have hmδ : m ≤ δ := by rw [hm]; exact max_le h2 (Nat.sub_le _ _)
  have hcon : (hchain n lam m H g).IsEdgeConnected lam := hchain_connected hH h1 hlm h2
  have : Nonempty (HVtx n W) := ⟨Sum.inl (0, a)⟩
  have hconn := hcon.connected (by omega)
  obtain ⟨f, hf⟩ := exists_isUnitPotential hconn (Sum.inl (Fin.last n, a)) (Sum.inl (0, a))
  rw [effectiveResistance_eq hconn hf]
  have hl0 : (0 : ℝ) < lam := by exact_mod_cast h1
  have hm0 : (0 : ℝ) < m := hl0.trans_le (by exact_mod_cast hlm)
  have hmr : max (lam : ℝ) (δ - lam) = m := by
    rw [hm, Nat.cast_max, Nat.cast_sub h2]
  rw [hmr]
  have key := sq_le_energy_mul hf (htest n W (lam / (m + lam)))
  rw [hchain_energy hmδ h2] at key
  have e1 : (m : ℝ) * (lam / (m + lam)) ^ 2 + lam * (1 - lam / (m + lam)) ^ 2
      = m * lam / (m + lam) := by field_simp; ring
  have e2 : htest n W ((lam : ℝ) / (m + lam)) (Sum.inl (Fin.last n, a))
      - htest n W ((lam : ℝ) / (m + lam)) (Sum.inl (0, a)) = n := by simp [htest]
  rw [e1, e2] at key
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : (Fin.last 0) = (0 : Fin 1) := rfl
    simp [this]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e3 : (n : ℝ) * (1 / lam + 1 / m) = n * (m + lam) / (m * lam) := by field_simp
  rw [e3, div_le_iff₀ (by positivity)]
  have e4 : (n : ℝ) * (m * lam / (m + lam)) * (f (Sum.inl (Fin.last n, a)) - f (Sum.inl (0, a)))
      = n * ((f (Sum.inl (Fin.last n, a)) - f (Sum.inl (0, a))) * (m * lam)) / (m + lam) := by ring
  rw [e4, le_div_iff₀ (by positivity)] at key
  refine le_of_mul_le_mul_left ?_ hn0
  calc (n : ℝ) * (n * (m + lam)) = n ^ 2 * (m + lam) := by ring
    _ ≤ _ := key

end Chain

open Classical in
/-- **Sharpness.** Let `r ≥ 2`, `1 ≤ λ ≤ δ ≤ (r - 1) q`. For every `n` there is a simple
`K_(r+1)`-free (even `r`-colourable) graph with `(n + 1) r q + n` vertices, minimum degree at least
`δ` and edge-connectivity at least `λ` in which two vertices have resistance at least
`n (1 / λ + 1 / max λ (δ - λ))`. -/
theorem exists_large_resistance_cliqueFree (r q n δ lam : ℕ) (hr : 2 ≤ r) (h1 : 1 ≤ lam)
    (h2 : lam ≤ δ) (hq : δ ≤ (r - 1) * q) :
    ∃ G : SimpleGraph (HVtx n (Fin r × Fin q)), G.Colorable r ∧ G.CliqueFree (r + 1) ∧
      G.IsEdgeConnected lam ∧ (∀ v, δ ≤ G.degree v) ∧
      Fintype.card (HVtx n (Fin r × Fin q)) = (n + 1) * (r * q) + n ∧
      ∃ x y, (n : ℝ) * (1 / lam + 1 / max (lam : ℝ) (δ - lam)) ≤ effectiveResistance G x y := by
  let l : Fin r := ⟨r - 1, by omega⟩
  obtain ⟨c⟩ : Nonempty (Fin δ ↪ {w : Fin r × Fin q // w.1 ≠ l}) :=
    Function.Embedding.nonempty_of_card_le (by rw [card_ne, Fintype.card_fin]; exact hq)
  let g : Fin δ ↪ Fin r × Fin q := c.trans (Function.Embedding.subtype _)
  have hg : ∀ t, (g t).1 ≠ l := fun t => (c t).2
  obtain ⟨m, hm⟩ : ∃ m, m = max lam (δ - lam) := ⟨_, rfl⟩
  have hsum : δ ≤ m + lam := by
    have : δ - lam ≤ m := by rw [hm]; exact le_max_right _ _
    omega
  have hmδ : m ≤ δ := by rw [hm]; exact max_le h2 (Nat.sub_le _ _)
  have hcol : (hchain n lam m (turan r q) g).Colorable r := by
    let κ : HVtx n (Fin r × Fin q) → Fin r := fun v => Sum.elim (fun p => p.2.1) (fun _ => l) v
    refine ⟨Coloring.mk κ ?_⟩
    rintro (p | i) (p' | j) h
    · exact h.2
    · rcases h with ⟨_, t, _, ht⟩ | ⟨_, t, _, ht⟩ <;>
        exact fun e => hg t (by rw [ht]; exact e)
    · rcases h with ⟨_, t, _, ht⟩ | ⟨_, t, _, ht⟩ <;>
        exact fun e => hg t (by rw [ht]; exact e.symm)
    · exact h.elim
  have hH : (turan r q).IsEdgeConnected lam := turan_connected (h2.trans hq)
  have : Nonempty (Fin r × Fin q) := ⟨g ⟨0, by omega⟩⟩
  refine ⟨hchain n lam m (turan r q) g, hcol, hcol.cliqueFree (Nat.lt_succ_self r),
    hchain_connected hH h1 (by rw [hm]; exact le_max_left _ _) h2, fun v => ?_, by simp,
    _, _, hchain_resistance hH h1 h2 hm (g ⟨0, by omega⟩)⟩
  refine hchain_degree (fun w => ?_) hmδ h2 hsum v
  have h3 : (univ.filter fun w' : Fin r × Fin q => w'.1 ≠ w.1).card = (r - 1) * q := by
    rw [← card_ne r q w.1, Fintype.card_subtype]
  rw [← card_neighborFinset_eq_degree]
  refine hq.trans (h3.symm.le.trans (card_le_card fun w' hw' => ?_))
  rw [mem_neighborFinset]
  exact (mem_filter.1 hw').2.symm

end CliqueFreeBound

#print axioms CliqueFreeBound.exists_large_resistance_cliqueFree
