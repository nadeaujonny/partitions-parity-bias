import ResistanceBound
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.IntervalCases

/-!
# The bound is attained for `λ = 1` and `λ = 2`

`λ = 1`: the ends of a path. `λ = 2`: the ends of a chain of triangles.
-/

open Finset SimpleGraph Matrix

namespace ResistanceBound

lemma lap_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (i : V) :
    (G.lapMatrix ℝ *ᵥ f) i = ∑ j, if G.Adj i j then f i - f j else 0 := by
  rw [lapMatrix_mulVec_apply, degree_eq_sum_if_adj, sum_mul, ← sum_filter]
  have : G.neighborFinset i = univ.filter (G.Adj i) := by ext j; simp
  rw [this, sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma sum_fin_ite {n : ℕ} (c : ℕ) (g : ℕ → ℝ) :
    ∑ j : Fin n, (if j.val = c then g j.val else 0) = if c < n then g c else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j = c then g j else 0) n, sum_ite_eq']
  simp

/-! ### `λ = 1`: paths -/

instance (n : ℕ) : DecidableRel (pathGraph n).Adj := fun i j =>
  decidable_of_iff (i.val + 1 = j.val ∨ j.val + 1 = i.val) pathGraph_adj.symm

lemma path_potential (m : ℕ) :
    IsUnitPotential (pathGraph (m + 1)) 0 (Fin.last m) (fun i => (m : ℝ) - i.val) := by
  funext i
  rw [lap_apply]
  have h : ∀ j : Fin (m + 1), (if (pathGraph (m + 1)).Adj i j then
      ((m : ℝ) - i.val) - ((m : ℝ) - j.val) else 0)
      = (if j.val = i.val + 1 then (1 : ℝ) else 0)
        + (if j.val = i.val - 1 then (if 1 ≤ i.val then (-1 : ℝ) else 0) else 0) := by
    intro j
    simp only [pathGraph_adj]
    by_cases h1 : j.val = i.val + 1
    · have h2 : ¬ j.val = i.val - 1 := by omega
      rw [if_pos (Or.inl h1.symm), if_pos h1, if_neg h2, h1]; push_cast; ring
    · by_cases h3 : j.val + 1 = i.val
      · have h2 : j.val = i.val - 1 := by omega
        have h4 : 1 ≤ i.val := by omega
        rw [if_pos (Or.inr h3), if_neg h1, if_pos h2, if_pos h4, ← h3]; push_cast; ring
      · rw [if_neg (by omega), if_neg h1]
        split_ifs <;> first | (exfalso; omega) | norm_num
  rw [sum_congr rfl fun j _ => h j, sum_add_distrib, sum_fin_ite _ fun _ => 1,
    sum_fin_ite _ fun _ => if 1 ≤ i.val then (-1 : ℝ) else 0]
  have hi := i.isLt
  simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- For `λ = 1` the bound `(h - 1) / c_1 = h - 1` is attained by the ends of a path. -/
theorem sharp_one (m : ℕ) :
    (pathGraph (m + 1)).IsEdgeConnected 1 ∧
    effectiveResistance (pathGraph (m + 1)) 0 (Fin.last m)
      = (Fintype.card (Fin (m + 1)) - 1) / c 1 := by
  have hc : (pathGraph (m + 1)).Connected := pathGraph_connected m
  refine ⟨isEdgeConnected_one.2 hc.preconnected, ?_⟩
  rw [effectiveResistance_eq hc (path_potential m)]
  have : c 1 = 1 := by decide +kernel
  simp [this]

/-! ### `λ = 2`: chains of triangles -/

/-- The chain of `m` triangles `{2j, 2j+1, 2j+2}`; consecutive triangles share a vertex. -/
def triangleChain (m : ℕ) : SimpleGraph (Fin (2 * m + 1)) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (i.val % 2 = 0 ∧ (i.val + 2 = j.val ∨ j.val + 2 = i.val))
  symm := ⟨fun i j h => by omega⟩
  loopless := ⟨fun i h => by omega⟩

instance (m : ℕ) : DecidableRel (triangleChain m).Adj := fun i j => by
  unfold triangleChain; infer_instance

lemma triangleChain_potential (m : ℕ) :
    IsUnitPotential (triangleChain m) 0 (Fin.last (2 * m))
      (fun i => ((2 * m : ℝ) - i.val) / 3) := by
  funext i
  rw [lap_apply]
  have h : ∀ j : Fin (2 * m + 1), (if (triangleChain m).Adj i j then
      ((2 * m : ℝ) - i.val) / 3 - ((2 * m : ℝ) - j.val) / 3 else 0)
      = (if j.val = i.val + 1 then (1 / 3 : ℝ) else 0)
        + (if j.val = i.val - 1 then (if 1 ≤ i.val then (-1 / 3 : ℝ) else 0) else 0)
        + (if j.val = i.val + 2 then (if i.val % 2 = 0 then (2 / 3 : ℝ) else 0) else 0)
        + (if j.val = i.val - 2 then
            (if 2 ≤ i.val ∧ i.val % 2 = 0 then (-2 / 3 : ℝ) else 0) else 0) := by
    intro j
    have e : ((2 * m : ℝ) - i.val) / 3 - ((2 * m : ℝ) - j.val) / 3
        = ((j.val : ℝ) - i.val) / 3 := by ring
    rw [e]
    by_cases hadj : (triangleChain m).Adj i j
    · rw [if_pos hadj]
      have hd : i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val % 2 = 0 ∧ (i.val + 2 = j.val ∨ j.val + 2 = i.val)) := hadj
      rcases hd with hd | hd | ⟨h2, hd | hd⟩
      · have : (j.val : ℝ) = i.val + 1 := by exact_mod_cast hd.symm
        rw [this]
        split_ifs <;> first | (exfalso; omega) | norm_num
      · have : (i.val : ℝ) = j.val + 1 := by exact_mod_cast hd.symm
        rw [this]
        split_ifs <;> first | (exfalso; omega) | norm_num
      · have : (j.val : ℝ) = i.val + 2 := by exact_mod_cast hd.symm
        rw [this]
        split_ifs <;> first | (exfalso; omega) | norm_num
      · have : (i.val : ℝ) = j.val + 2 := by exact_mod_cast hd.symm
        rw [this]
        split_ifs <;> first | (exfalso; omega) | norm_num
    · rw [if_neg hadj]
      have hd : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val % 2 = 0 ∧ (i.val + 2 = j.val ∨ j.val + 2 = i.val))) := hadj
      split_ifs <;> first | (exfalso; omega) | norm_num
  rw [sum_congr rfl fun j _ => h j, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_fin_ite _ fun _ => 1 / 3, sum_fin_ite _ fun _ => if 1 ≤ i.val then (-1 / 3 : ℝ) else 0,
    sum_fin_ite _ fun _ => if i.val % 2 = 0 then (2 / 3 : ℝ) else 0,
    sum_fin_ite _ fun _ => if 2 ≤ i.val ∧ i.val % 2 = 0 then (-2 / 3 : ℝ) else 0]
  have hi := i.isLt
  simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma triangleChain_step {m : ℕ} (e : Sym2 (Fin (2 * m + 1))) (k : ℕ) (hk : k + 1 < 2 * m + 1) :
    ((triangleChain m).deleteEdges {e}).Reachable ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
  by_cases he : s((⟨k, by omega⟩ : Fin (2 * m + 1)), ⟨k + 1, hk⟩) = e
  · -- go round the triangle
    subst he
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have hk2 : k + 2 < 2 * m + 1 := by omega
      refine Reachable.trans (v := ⟨k + 2, hk2⟩) (Adj.reachable ?_) (Adj.reachable ?_)
      · rw [deleteEdges_adj]
        refine ⟨Or.inr (Or.inr ⟨h, Or.inl rfl⟩), ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff]; omega
      · rw [deleteEdges_adj]
        refine ⟨Or.inr (Or.inl rfl), ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff]; omega
    · refine Reachable.trans (v := ⟨k - 1, by omega⟩) (Adj.reachable ?_) (Adj.reachable ?_)
      · rw [deleteEdges_adj]
        refine ⟨Or.inr (Or.inl (by simp only; omega)), ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff]; omega
      · rw [deleteEdges_adj]
        refine ⟨Or.inr (Or.inr ⟨by simp only; omega, Or.inl (by simp only; omega)⟩), ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff]; omega
  · refine Adj.reachable ?_
    rw [deleteEdges_adj]
    exact ⟨Or.inl rfl, he⟩

lemma triangleChain_isEdgeConnected (m : ℕ) : (triangleChain m).IsEdgeConnected 2 := by
  rw [isEdgeConnected_two]
  intro e
  have h0 : ∀ k (hk : k < 2 * m + 1),
      ((triangleChain m).deleteEdges {e}).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.rfl
    | succ k ih => intro hk; exact (ih (by omega)).trans (triangleChain_step e k hk)
  intro u v
  exact (h0 u.val u.isLt).symm.trans (h0 v.val v.isLt)

/-- For `λ = 2` the bound `(h - 1) / c_2 = (h - 1) / 3` is attained by the ends of a chain of
triangles. -/
theorem sharp_two (m : ℕ) :
    (triangleChain m).IsEdgeConnected 2 ∧
    effectiveResistance (triangleChain m) 0 (Fin.last (2 * m))
      = (Fintype.card (Fin (2 * m + 1)) - 1) / c 2 := by
  have h := triangleChain_isEdgeConnected m
  refine ⟨h, ?_⟩
  rw [effectiveResistance_eq (h.connected (by norm_num)) (triangleChain_potential m)]
  have : c 2 = 3 := by decide +kernel
  simp [this]

end ResistanceBound

#print axioms ResistanceBound.sharp_one
#print axioms ResistanceBound.sharp_two
