import DegreeBound
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Effective resistance in clique-free graphs

`G` is a simple `K_(r+1)`-free graph (`r ≥ 2`) with `h` vertices, minimum degree at least `δ` and
edge-connectivity at least `λ`, `1 ≤ λ ≤ δ`; every edge is a unit resistor. We prove the upper bound
of the note `resistance-forbidden-subgraphs.pdf` for complete graphs: for `δ → ∞`, uniformly in
`λ`, `h` and `G`, every effective resistance is at most
`(1 + o(1)) * ((r - 1) / r) * (h / δ) * (1 / λ + 1 / max λ (δ - λ))`.

* `cluster`: the new step. A set that contains a small potential neighbourhood of a vertex that is
  not light has at least about `r / (r - 1) * δ` vertices.
* `effectiveResistance_le_cliqueFree`: the bound for `K_(r+1)`-free graphs.
* `effectiveResistance_le_triangleFree`: the case `r = 2`.
* `effectiveResistance_le_fourCycleFree`: the bound with `δ ^ 2` in place of `r / (r - 1) * δ` for
  graphs without a cycle of length four.
-/

open Finset SimpleGraph Matrix

namespace CliqueFreeBound

open ResistanceBound DegreeBound

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Neighbours of `u` whose value differs from that of `u` by at least `η`. -/
noncomputable def far (G : SimpleGraph V) [DecidableRel G.Adj] (φ : V → ℝ) (η : ℝ) (u : V) : Finset V :=
  univ.filter fun v => G.Adj u v ∧ η ≤ |φ u - φ v|

/-- Neighbours of `u` whose value differs from that of `u` by less than `η`. -/
noncomputable def near (G : SimpleGraph V) [DecidableRel G.Adj] (φ : V → ℝ) (η : ℝ) (u : V) : Finset V :=
  univ.filter fun v => G.Adj u v ∧ |φ u - φ v| < η

/-- Light vertices: at least `s` far neighbours. -/
noncomputable def light (G : SimpleGraph V) [DecidableRel G.Adj] (φ : V → ℝ) (η s : ℝ) : Finset V :=
  univ.filter fun u => s ≤ (far G φ η u).card

lemma card_near_add_far (φ : V → ℝ) (η : ℝ) (u : V) :
    (near G φ η u).card + (far G φ η u).card = G.degree u := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_union_of_disjoint]
  · congr 1; ext v
    simp only [near, far, mem_union, mem_filter, mem_univ, true_and, mem_neighborFinset]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h; rcases lt_or_ge |φ u - φ v| η with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h1⟩
  · rw [Finset.disjoint_left]; intro v h1 h2
    exact absurd (mem_filter.1 h1).2.2 (not_lt.2 (mem_filter.1 h2).2.2)

omit [DecidableEq V] in
/-- Every light vertex costs energy. -/
lemma light_card (φ : V → ℝ) {η s : ℝ} (hη : 0 ≤ η) :
    (light G φ η s).card * (s * η ^ 2) ≤ 2 * energy G φ := by
  classical
  have e : 2 * energy G φ = ∑ u, ∑ v, if G.Adj u v then (φ u - φ v) ^ 2 else 0 := by
    unfold energy; ring
  rw [e, ← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum fun u hu => ?_)
    (sum_le_sum_of_subset_of_nonneg (subset_univ (light G φ η s)) fun u _ _ =>
      sum_nonneg fun v _ => by split_ifs <;> positivity)
  have h1 : s ≤ (far G φ η u).card := (mem_filter.1 hu).2
  calc s * η ^ 2 ≤ (far G φ η u).card * η ^ 2 := by gcongr
    _ = ∑ v ∈ far G φ η u, η ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ far G φ η u, (if G.Adj u v then (φ u - φ v) ^ 2 else 0) :=
        sum_le_sum fun v hv => by
          have h2 := (mem_filter.1 hv).2
          rw [if_pos h2.1, ← sq_abs (φ u - φ v)]
          exact pow_le_pow_left₀ hη h2.2 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => by
        split_ifs <;> positivity

/-- **Cluster lemma.** Let `G` be `K_(r+1)`-free, `v₀` not light, and let `S` contain all vertices
with a value closer than `2η` to that of `v₀`. Then `S` has at least about `r / (r - 1) * δ`
vertices. Proof: otherwise a clique of `r + 1` vertices can be built greedily. -/
lemma cluster {r δ : ℕ} (hG : G.CliqueFree (r + 1)) (hr : 1 ≤ r) (hδ : ∀ v, δ ≤ G.degree v)
    (φ : V → ℝ) {η s : ℝ} {v₀ : V} (hv₀ : v₀ ∉ light G φ η s) (hη : 0 < η) (S : Finset V)
    (hS : ∀ w, |φ w - φ v₀| < 2 * η → w ∈ S) :
    r * (δ - s) ≤ (r - 1) * S.card + (light G φ η s).card := by
  classical
  by_contra hcon
  push Not at hcon
  have hnear : ∀ u, u ∉ light G φ η s → (δ : ℝ) - s ≤ (near G φ η u).card := by
    intro u hu
    have h1 : ((far G φ η u).card : ℝ) < s := by
      by_contra h; exact hu (mem_filter.2 ⟨mem_univ _, not_lt.1 h⟩)
    have h2 : ((near G φ η u).card : ℝ) + (far G φ η u).card = G.degree u := by
      exact_mod_cast card_near_add_far φ η u
    have h3 : (δ : ℝ) ≤ G.degree u := by exact_mod_cast hδ u
    linarith
  have hsub : ∀ u, |φ u - φ v₀| < η → near G φ η u ⊆ S := fun u hu w hw => hS w (by
    have h1 := (mem_filter.1 hw).2.2
    rw [abs_lt] at h1 hu ⊢; constructor <;> linarith [h1.1, h1.2, hu.1, hu.2])
  have hv0 : |φ v₀ - φ v₀| < η := by simpa using hη
  have hS1 : (δ : ℝ) - s ≤ S.card :=
    (hnear v₀ hv₀).trans (by exact_mod_cast card_le_card (hsub v₀ hv0))
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hind : ∀ j : ℕ, 1 ≤ j → j ≤ r + 1 → ∃ C : Finset V, C.card = j ∧ v₀ ∈ C ∧
      G.IsClique C ∧ ∀ c ∈ C, c ∉ light G φ η s ∧ |φ c - φ v₀| < η := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      exact ⟨{v₀}, card_singleton _, mem_singleton_self _, by simp, fun c hc => by
        rw [mem_singleton.1 hc]; exact ⟨hv₀, hv0⟩⟩
    | succ j hj ih =>
      intro hjr
      obtain ⟨C, hC, hvC, hcl, hCn⟩ := ih (by omega)
      let B : Finset V := light G φ η s ∪ C.biUnion fun c => S \ near G φ η c
      have hB : (B.card : ℝ) < S.card := by
        have h1 : (B.card : ℝ) ≤ (light G φ η s).card + ∑ c ∈ C, ((S \ near G φ η c).card : ℝ) := by
          exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
        have h2 : ∑ c ∈ C, ((S \ near G φ η c).card : ℝ) ≤ ∑ c ∈ C, ((S.card : ℝ) - (δ - s)) :=
          sum_le_sum fun c hc => by
            have h3 := card_sdiff_add_card_eq_card (hsub c (hCn c hc).2)
            have h4 : ((S \ near G φ η c).card : ℝ) + (near G φ η c).card = S.card := by
              exact_mod_cast h3
            linarith [hnear c (hCn c hc).1]
        rw [sum_const, nsmul_eq_mul, hC] at h2
        have h5 : (j : ℝ) ≤ r := by exact_mod_cast (by omega : j ≤ r)
        have h6 : (j : ℝ) * (S.card - (δ - s)) ≤ r * (S.card - (δ - s)) :=
          mul_le_mul_of_nonneg_right h5 (by linarith)
        nlinarith
      obtain ⟨w, hwS, hwB⟩ : ∃ w ∈ S, w ∉ B := by
        by_contra h; push Not at h
        have : (S.card : ℝ) ≤ B.card := by exact_mod_cast card_le_card h
        linarith
      have hw1 : w ∉ light G φ η s := fun h => hwB (mem_union_left _ h)
      have hw2 : ∀ c ∈ C, G.Adj c w ∧ |φ c - φ w| < η := fun c hc => by
        by_contra h
        refine hwB (mem_union_right _ (mem_biUnion.2 ⟨c, hc, mem_sdiff.2 ⟨hwS, fun h' => h ?_⟩⟩))
        exact (mem_filter.1 h').2
      have hwC : w ∉ C := fun h => (hw2 w h).1.ne rfl
      refine ⟨insert w C, by rw [card_insert_of_notMem hwC, hC], mem_insert_of_mem hvC, ?_, ?_⟩
      · rw [coe_insert, isClique_insert]
        exact ⟨hcl, fun c hc _ => (hw2 c hc).1.symm⟩
      · intro c hc
        rcases mem_insert.1 hc with h | h
        · rw [h]; refine ⟨hw1, ?_⟩; rw [abs_sub_comm]; exact (hw2 v₀ hvC).2
        · exact hCn c h
  obtain ⟨C, hC, _, hcl, _⟩ := hind (r + 1) (by omega) le_rfl
  exact hG C ⟨hcl, hC⟩

/-- Cluster property: if there are at most `M` light vertices, then every set that contains the
`L η`-neighbourhood of a vertex that is not light has more than `A` vertices. -/
def HasClusters (G : SimpleGraph V) [DecidableRel G.Adj] (L s A M : ℝ) : Prop :=
  ∀ (φ : V → ℝ) (η : ℝ) (v₀ : V) (S : Finset V), 0 < η → v₀ ∉ light G φ η s →
    ((light G φ η s).card : ℝ) ≤ M → (∀ w, |φ w - φ v₀| < L * η → w ∈ S) → A < S.card

/-- `K_(q+1)`-free graphs have clusters of about `q / (q - 1) * δ` vertices. -/
lemma hasClusters_cliqueFree {q δ : ℕ} (hG : G.CliqueFree (q + 1)) (hq : 2 ≤ q)
    (hδ : ∀ v, δ ≤ G.degree v) {t A M : ℝ} (hA : (q - 1) * A + M < q * (δ - t * δ)) :
    HasClusters G 2 (t * δ) A M := by
  intro φ η v₀ S hη hv hL hS
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h := cluster hG (by omega) hδ φ hv hη S hS
  by_contra hc; push Not at hc
  have := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ q - 1)
  linarith

/-- In a graph without a cycle of length four, two vertices have at most one common neighbour. -/
def FourCycleFree (G : SimpleGraph V) : Prop :=
  ∀ u v a b : V, u ≠ v → G.Adj u a → G.Adj v a → G.Adj u b → G.Adj v b → a = b

/-- Graphs without a cycle of length four have clusters of about `δ ^ 2` vertices. -/
lemma hasClusters_fourCycleFree {δ : ℕ} (hG : FourCycleFree G) (hδ : ∀ v, δ ≤ G.degree v)
    {t A M : ℝ} (h1 : 1 ≤ (1 - t) * δ) (hA : A < ((1 - t) * δ - M) * ((1 - t) * δ - 1)) :
    HasClusters G 2 (t * δ) A M := by
  classical
  intro φ η v₀ S hη hv hL hS
  have hnear : ∀ u, u ∉ light G φ η (t * δ) → (1 - t) * δ ≤ (near G φ η u).card := by
    intro u hu
    have h1 : ((far G φ η u).card : ℝ) < t * δ := by
      by_contra h; exact hu (mem_filter.2 ⟨mem_univ _, not_lt.1 h⟩)
    have h2 : ((near G φ η u).card : ℝ) + (far G φ η u).card = G.degree u := by
      exact_mod_cast card_near_add_far φ η u
    have h3 : (δ : ℝ) ≤ G.degree u := by exact_mod_cast hδ u
    linarith
  let N := near G φ η v₀ \ light G φ η (t * δ)
  have hN : (1 - t) * δ - M ≤ N.card := by
    have h2 : (near G φ η v₀).card ≤ N.card + (light G φ η (t * δ)).card := by
      have := card_le_card (subset_union_left (s₁ := near G φ η v₀) (s₂ := light G φ η (t * δ)))
      rw [← sdiff_union_self_eq_union] at this
      exact this.trans (card_union_le _ _)
    have h3 : ((near G φ η v₀).card : ℝ) ≤ N.card + (light G φ η (t * δ)).card := by
      exact_mod_cast h2
    linarith [hnear v₀ hv]
  have hNv : ∀ u ∈ N, G.Adj v₀ u ∧ |φ v₀ - φ u| < η ∧ u ∉ light G φ η (t * δ) := fun u hu => by
    have h2 := mem_sdiff.1 hu
    exact ⟨(mem_filter.1 h2.1).2.1, (mem_filter.1 h2.1).2.2, h2.2⟩
  have hdis : (N : Set V).PairwiseDisjoint fun u => (near G φ η u).erase v₀ := by
    intro u hu u' hu' huu'
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    have h2 := mem_erase.1 hw
    have h3 := mem_erase.1 hw'
    exact h2.1 (hG u u' w v₀ huu' (mem_filter.1 h2.2).2.1 (mem_filter.1 h3.2).2.1
      (hNv u hu).1.symm (hNv u' hu').1.symm)
  have hsub : (N.biUnion fun u => (near G φ η u).erase v₀) ⊆ S := by
    intro w hw
    obtain ⟨u, hu, hw⟩ := mem_biUnion.1 hw
    refine hS w ?_
    have h2 := (mem_filter.1 (mem_erase.1 hw).2).2.2
    have h3 := (hNv u hu).2.1
    rw [abs_lt] at h2 h3 ⊢
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have hcard : (N.card : ℝ) * ((1 - t) * δ - 1) ≤ S.card := by
    calc (N.card : ℝ) * ((1 - t) * δ - 1) = ∑ u ∈ N, ((1 - t) * δ - 1) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ N, (((near G φ η u).erase v₀).card : ℝ) := sum_le_sum fun u hu => by
          have h2 : (near G φ η u).card ≤ ((near G φ η u).erase v₀).card + 1 := by
            have := pred_card_le_card_erase (s := near G φ η u) (a := v₀); omega
          have h3 : ((near G φ η u).card : ℝ) ≤ ((near G φ η u).erase v₀).card + 1 := by
            exact_mod_cast h2
          linarith [hnear u (hNv u hu).2.2]
      _ = ((N.biUnion fun u => (near G φ η u).erase v₀).card : ℝ) := by
          rw [card_biUnion hdis]; push_cast; rfl
      _ ≤ _ := by exact_mod_cast card_le_card hsub
  exact hA.trans_le ((mul_le_mul_of_nonneg_right hN (by linarith)).trans hcard)

/-- The whole graph is a cluster. -/
lemma card_gt {L s A M : ℝ} (hcl : HasClusters G L s A M) (hs : 0 < s) (hM : 0 ≤ M) (x : V) :
    A < Fintype.card V := by
  classical
  have hl : light G (fun _ => (0 : ℝ)) 1 s = ∅ := by
    ext u
    simp only [light, far, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_le]
    have : (univ.filter fun v => G.Adj u v ∧ (1 : ℝ) ≤ |(0 : ℝ) - 0|) = ∅ := by
      ext v; simp
    rw [this]; simpa using hs
  have h := hcl (fun _ => (0 : ℝ)) 1 x univ one_pos (by rw [hl]; simp) (by rw [hl]; simpa using hM)
    (fun w _ => mem_univ w)
  rwa [card_univ] at h

/-- Few light vertices. -/
lemma light_le {δ : ℕ} (hδ0 : (0 : ℝ) < δ) (φ : V → ℝ) {t η M E : ℝ} {L : ℝ} (hL0 : 0 < L) (hη : 0 < η) (hM0 : 0 ≤ M)
    (hM : M * (t * η ^ 2) = 2 * L ^ 2) (hE : energy G φ ≤ E) :
    ((light G φ (η / L) (t * δ)).card : ℝ) * δ ≤ M * E := by
  have h1 := light_card (G := G) φ (η := η / L) (s := t * δ) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (by linarith : 2 * energy G φ ≤ 2 * E)) hM0
  have h3 : M * ((light G φ (η / L) (t * δ)).card * (t * δ * (η / L) ^ 2))
      = 2 * ((light G φ (η / L) (t * δ)).card * δ) := by
    calc _ = (M * (t * η ^ 2)) / L ^ 2 * ((light G φ (η / L) (t * δ)).card * δ) := by
          rw [div_pow]; ring
      _ = _ := by rw [hM]; field_simp
  rw [h3] at h2; linarith

open Classical in
/-- **Stretch lemma** for graphs with the cluster property. -/
lemma window' {lam δ : ℕ} (hG : G.IsEdgeConnected lam)
    (hδ : ∀ v, δ ≤ G.degree v) (h1 : 1 ≤ lam) (h2 : lam ≤ δ) {L t η M A : ℝ} (hL0 : 0 < L) (_ht : 0 < t)
    (_ht1 : t < 1) (hη : 0 < η) (hη2 : η < 1 / 2) (hM : M * (t * η ^ 2) = 2 * L ^ 2) (hM1 : 1 ≤ M)
    (hMδ : 4 * M ^ 2 ≤ δ) (hcl : HasClusters G L (t * δ) A M) {φ : V → ℝ}
    (hφ : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1) {x y : V} (hx : φ x = 1) (hy : φ y = 0)
    (hS : ((mid φ).card : ℝ) ≤ A) :
    (1 - 2 * η) ^ 2 * (1 - 4 * M ^ 2 / δ) * P lam δ ≤ energy G φ := by
  have h1' : (1 : ℝ) ≤ lam := by exact_mod_cast h1
  have h2' : (lam : ℝ) ≤ δ := by exact_mod_cast h2
  have hδ0 : (0 : ℝ) < δ := by linarith
  have hP := P_le (by linarith : (0 : ℝ) < lam) h2'
  have hP0 : 0 ≤ P lam δ := P_nonneg (by linarith)
  have hf := factor_mem hη hη2 (by positivity : 0 ≤ 4 * M ^ 2 / (δ : ℝ))
    ((div_le_one hδ0).2 hMδ)
  rcases le_or_gt (P lam δ) (energy G φ) with hE | hE
  · exact (mul_le_of_le_one_left hP0 hf.2).trans hE
  have hab : η < 1 - η := by linarith
  have hLη : L * (η / L) = η := by field_simp
  let ψ : V → ℝ := fun v => clip η (1 - η) (φ v)
  have hin : ∀ u ∈ mid ψ, η < φ u ∧ φ u < 1 - η := fun u hu =>
    clip_inner hab (mem_filter.1 hu).2.1 (mem_filter.1 hu).2.2
  have hL := light_le (G := G) hδ0 φ hL0 hη (by linarith) hM (hE.le.trans hP.1)
  have hLM : ((light G φ (η / L) (t * δ)).card : ℝ) ≤ M :=
    le_of_mul_le_mul_right (hL.trans (by gcongr)) hδ0
  have hsub : mid ψ ⊆ light G φ (η / L) (t * δ) := fun u hu => by
    by_contra hul
    have h3 := hin u hu
    have h4 := hcl φ (η / L) u (mid φ) (by positivity) hul hLM (fun w hw => by
      rw [hLη, abs_lt] at hw
      exact mem_filter.2 ⟨mem_univ _, by linarith [hw.1], by linarith [hw.2]⟩)
    exact absurd hS (not_le.2 h4)
  have hK : ((mid ψ).card : ℝ) * δ ≤ M * lam := by
    have : ((mid ψ).card : ℝ) ≤ (light G φ (η / L) (t * δ)).card := by
      exact_mod_cast card_le_card hsub
    exact (mul_le_mul_of_nonneg_right this hδ0.le).trans hL
  have hψ : ∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1 := fun v => clip_mem hab _
  have hψx : ψ x = 1 := clip_top hab (by rw [hx]; linarith)
  have hψy : ψ y = 0 := clip_bot (by rw [hy]; exact hη.le)
  have key := arith hM1 hMδ h1' h2' hK (light_one hG hψ hψx hψy)
    fun s l hs hsδ hl hl0 hls => light_two hG hδ hψ hψx hψy hs hsδ hl hl0 hls
  have hc := energy_clip_le (G := G) hab φ
  have e : 1 - η - η = 1 - 2 * η := by ring
  rw [e] at hc
  calc _ = (1 - 2 * η) ^ 2 * ((1 - 4 * M ^ 2 / δ) * P lam δ) := by ring
    _ ≤ (1 - 2 * η) ^ 2 * energy G ψ := by gcongr
    _ ≤ _ := hc

open Classical in
/-- **End lemma** for graphs with the cluster property. -/
lemma window_end' {δ : ℕ}
    (hδ : ∀ v, δ ≤ G.degree v) {L t η M A : ℝ} (hL0 : 0 < L) (_ht : 0 < t) (_ht1 : t < 1) (hη : 0 < η)
    (hη2 : η < 1 / 2) (hM : M * (t * η ^ 2) = 2 * L ^ 2) (hM1 : 1 ≤ M) (hMδ : 4 * M ^ 2 ≤ δ)
    (hcl : HasClusters G L (t * δ) A M) {φ : V → ℝ}
    (hφ : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1) {y : V} (hy : φ y = 0)
    (hS : ((univ.filter fun v => φ v < 1).card : ℝ) ≤ A) :
    (δ - M) * (1 - η) ^ 2 ≤ energy G φ := by
  have hMd : M ≤ δ := by nlinarith
  have hδ0 : (0 : ℝ) < δ := by linarith
  rcases le_or_gt (δ : ℝ) (energy G φ) with hE | hE
  · refine le_trans ?_ hE
    have : (1 - η) ^ 2 ≤ 1 := by nlinarith
    calc (δ - M) * (1 - η) ^ 2 ≤ (δ - M) * 1 := by gcongr
      _ ≤ _ := by linarith
  have hL := light_le (G := G) hδ0 φ hL0 hη (by linarith) hM hE.le
  have hLM : ((light G φ (η / L) (t * δ)).card : ℝ) ≤ M := le_of_mul_le_mul_right hL hδ0
  set B := univ.filter fun v => φ v < 1 - η with hB
  have hsub : B ⊆ light G φ (η / L) (t * δ) := fun u hu => by
    by_contra hul
    have h3 : φ u < 1 - η := (mem_filter.1 hu).2
    have h4 := hcl φ (η / L) u (univ.filter fun v => φ v < 1) (by positivity) hul hLM
      (fun w hw => by
        rw [show L * (η / L) = η by field_simp, abs_lt] at hw
        exact mem_filter.2 ⟨mem_univ _, by linarith [hw.2]⟩)
    exact absurd hS (not_le.2 h4)
  have hBM : (B.card : ℝ) ≤ M := le_trans (by exact_mod_cast card_le_card hsub) hLM
  have h2 := energy_ge_card (G := G) φ {y} Bᶜ
    (by
      rw [disjoint_singleton_left, mem_compl, not_not]
      exact mem_filter.2 ⟨mem_univ _, by rw [hy]; linarith⟩) (t := δ - M) (η := 1 - η)
    (by linarith)
    (fun u _ => le_trans (by linarith) (nb_compl_ge hδ u B))
    (fun u hu v hv => by
      rw [mem_singleton.1 hu, hy, zero_sub, abs_neg, abs_of_nonneg (hφ v).1]
      by_contra h; exact (mem_compl.1 hv) (mem_filter.2 ⟨mem_univ _, not_le.1 h⟩))
  simpa using h2

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Explicit form.** If clusters have more than `A` vertices, `M = 2 L² / (t η²)` and `4 M² ≤ δ`, then
`R (1 - 2η)² (1 - 4 M² / δ) A P(λ, δ) ≤ h`. -/
theorem resistance_mul_le_of_clusters {lam δ : ℕ} (hG : G.IsEdgeConnected lam)
    (hδ : ∀ v, δ ≤ G.degree v) (h1 : 1 ≤ lam) (h2 : lam ≤ δ) {L t η M A : ℝ} (hL0 : 0 < L) (ht : 0 < t)
    (ht1 : t < 1) (hη : 0 < η) (hη2 : η < 1 / 2) (hM : M * (t * η ^ 2) = 2 * L ^ 2) (hM1 : 1 ≤ M)
    (hMδ : 4 * M ^ 2 ≤ δ) (hA0 : 0 ≤ A) (hcl : HasClusters G L (t * δ) A M)
    {x y : V} {f : V → ℝ} (hf : IsUnitPotential G x y f) :
    (f x - f y) * (A * ((1 - 2 * η) ^ 2 * (1 - 4 * M ^ 2 / δ) * P lam δ)) ≤ Fintype.card V := by
  have h1' : (1 : ℝ) ≤ lam := by exact_mod_cast h1
  have h2' : (lam : ℝ) ≤ δ := by exact_mod_cast h2
  have hδ0 : (0 : ℝ) < δ := by linarith
  have hP := P_le (by linarith : (0 : ℝ) < lam) h2'
  have hP0 : 0 ≤ P lam δ := P_nonneg (by linarith)
  have hfac := factor_mem hη hη2 (by positivity : 0 ≤ 4 * M ^ 2 / (δ : ℝ))
    ((div_le_one hδ0).2 hMδ)
  set W := (1 - 2 * η) ^ 2 * (1 - 4 * M ^ 2 / δ) * P lam δ with hW
  have hW0 : 0 ≤ W := mul_nonneg hfac.1 hP0
  have hWend : 2 * W ≤ (δ - M) * (1 - η) ^ 2 := by
    have a1 : 2 * W ≤ (1 - 2 * η) ^ 2 * (1 - 4 * M ^ 2 / δ) * δ := by
      rw [hW]; nlinarith [mul_le_mul_of_nonneg_left hP.2 hfac.1]
    have a2 : (1 - 2 * η) ^ 2 * (1 - 4 * M ^ 2 / δ) * δ = (1 - 2 * η) ^ 2 * (δ - 4 * M ^ 2) := by
      field_simp
    have a3 : (1 - 2 * η) ^ 2 ≤ (1 - η) ^ 2 := by nlinarith
    have a4 : (δ : ℝ) - 4 * M ^ 2 ≤ δ - M := by nlinarith
    rw [a2] at a1
    refine a1.trans ?_
    rw [mul_comm]
    exact mul_le_mul a4 a3 (sq_nonneg _) (by nlinarith)
  -- number of vertices in a stretch
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌊A⌋₊ := ⟨_, rfl⟩
  have hrle : (r : ℝ) ≤ A := by rw [hr]; exact Nat.floor_le hA0
  have hrlt : A < r + 1 := by rw [hr]; exact Nat.lt_floor_add_one _
  have hcardA : r + 1 ≤ Fintype.card V := by
    have h := card_gt hcl (by positivity) (by linarith) x
    have : (r : ℝ) < Fintype.card V := hrle.trans_lt h
    exact_mod_cast this
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card V = N + 1 := ⟨Fintype.card V - 1, by omega⟩
  let e : Fin (N + 1) ≃ V := (Fintype.equivFinOfCardEq hN).symm
  let σ : Fin (N + 1) ≃ V := (Tuple.sort (f ∘ e)).trans e
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort (f ∘ e)
  let τ : ℕ → V := fun n => σ ⟨min n N, by omega⟩
  let X : ℕ → ℝ := fun n => f (τ n)
  have hX : Monotone X := fun i j hij => hmono (by
    rw [Fin.le_def]; exact min_le_min hij le_rfl)
  have hidx : ∀ v n, f v < X n → (σ.symm v).val < n := by
    intro v n h
    by_contra hc
    have : X n ≤ f v := by
      have h3 : (⟨min n N, by omega⟩ : Fin (N + 1)) ≤ σ.symm v := by
        rw [Fin.le_def]; exact (min_le_left _ _).trans (not_lt.1 hc)
      simpa using hmono h3
    linarith
  have hidx' : ∀ v n, X n < f v → n < (σ.symm v).val := by
    intro v n h
    by_contra hc
    have : f v ≤ X n := by
      have h3 : σ.symm v ≤ (⟨min n N, by omega⟩ : Fin (N + 1)) := by
        rw [Fin.le_def]; have := (σ.symm v).isLt; simp only []; omega
      simpa using hmono h3
    linarith
  have hinj : ∀ T : Finset V, Set.InjOn (fun v => (σ.symm v).val) T := fun T u _ v _ h =>
    σ.symm.injective (Fin.ext h)
  -- one stretch
  have hstep : ∀ i j, i ≤ j → j ≤ i + (r + 1) → (X j - X i) * W ≤ 1 := by
    intro i j hij hj
    rcases (hX hij).eq_or_lt with h | h
    · rw [h, sub_self, zero_mul]; exact zero_le_one
    have hc : (mid fun v => clip (X i) (X j) (f v)).card ≤ r := by
      have h3 : (mid fun v => clip (X i) (X j) (f v)).card ≤ (Ioo i j).card :=
        card_le_card_of_injOn (fun v => (σ.symm v).val) (fun v hv => by
          have h4 := clip_inner h (mem_filter.1 hv).2.1 (mem_filter.1 hv).2.2
          exact mem_coe.2 (mem_Ioo.2 ⟨hidx' v i h4.1, hidx v j h4.2⟩)) (hinj _)
      rw [Nat.card_Ioo] at h3; omega
    have h5 := window' hG hδ h1 h2 hL0 ht ht1 hη hη2 hM hM1 hMδ hcl (φ := fun v => clip (X i) (X j) (f v))
      (fun v => clip_mem h _) (x := τ j) (y := τ i) (clip_top h le_rfl) (clip_bot le_rfl)
      (le_trans (by exact_mod_cast hc) hrle)
    exact (mul_le_mul_of_nonneg_left h5 (sub_pos.2 h).le).trans (current_clip hf h)
  have hbot : (X r - X 0) * (2 * W) ≤ 1 := by
    rcases (hX (Nat.zero_le r)).eq_or_lt with h | h
    · rw [h, sub_self, zero_mul]; exact zero_le_one
    have hc : (univ.filter fun v => clip (X 0) (X r) (f v) < 1).card ≤ r := by
      have h3 : (univ.filter fun v => clip (X 0) (X r) (f v) < 1).card ≤ (range r).card :=
        card_le_card_of_injOn (fun v => (σ.symm v).val) (fun v hv => by
          refine mem_coe.2 (mem_range.2 (hidx v r ?_))
          by_contra h4
          have h5 := (mem_filter.1 hv).2
          rw [clip_top h (not_lt.1 h4)] at h5; exact lt_irrefl _ h5) (hinj _)
      rwa [card_range] at h3
    have h5 := window_end' hδ hL0 ht ht1 hη hη2 hM hM1 hMδ hcl (φ := fun v => clip (X 0) (X r) (f v))
      (fun v => clip_mem h _) (y := τ 0) (clip_bot le_rfl) (le_trans (by exact_mod_cast hc) hrle)
    exact (mul_le_mul_of_nonneg_left (hWend.trans h5) (sub_pos.2 h).le).trans (current_clip hf h)
  have htop : (X N - X (N - r)) * (2 * W) ≤ 1 := by
    rcases (hX (Nat.sub_le N r)).eq_or_lt with h | h
    · rw [h, sub_self, zero_mul]; exact zero_le_one
    have hc : (univ.filter fun v => 1 - clip (X (N - r)) (X N) (f v) < 1).card ≤ r := by
      have h3 : (univ.filter fun v => 1 - clip (X (N - r)) (X N) (f v) < 1).card
          ≤ (Ioc (N - r) N).card :=
        card_le_card_of_injOn (fun v => (σ.symm v).val) (fun v hv => by
          refine mem_coe.2 (mem_Ioc.2 ⟨hidx' v _ ?_, Nat.lt_succ_iff.1 (σ.symm v).isLt⟩)
          by_contra h4
          have h5 := (mem_filter.1 hv).2
          rw [clip_bot (not_lt.1 h4)] at h5; linarith) (hinj _)
      rw [Nat.card_Ioc] at h3; omega
    have h5 := window_end' hδ hL0 ht ht1 hη hη2 hM hM1 hMδ hcl
      (φ := fun v => 1 - clip (X (N - r)) (X N) (f v))
      (fun v => by have := clip_mem h (f v); constructor <;> linarith) (y := τ N)
      (by have := clip_top h (le_refl (X N)); simp only [X] at this ⊢; rw [this, sub_self])
      (le_trans (by exact_mod_cast hc) hrle)
    have h6 : energy G (fun v => 1 - clip (X (N - r)) (X N) (f v))
        = energy G (fun v => clip (X (N - r)) (X N) (f v)) := by
      unfold energy
      congr 1
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [h6] at h5
    exact (mul_le_mul_of_nonneg_left (hWend.trans h5) (sub_pos.2 h).le).trans (current_clip hf h)
  have hwalk : ∀ n : ℕ, (X (r + n * (r + 1)) - X r) * W ≤ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h7 : r + (n + 1) * (r + 1) = r + n * (r + 1) + (r + 1) := by ring
      have := hstep (r + n * (r + 1)) (r + (n + 1) * (r + 1)) (by omega) (by omega)
      have h8 : (X (r + (n + 1) * (r + 1)) - X r) * W
          = (X (r + (n + 1) * (r + 1)) - X (r + n * (r + 1))) * W
            + (X (r + n * (r + 1)) - X r) * W := by ring
      rw [h8]; push_cast; linarith
  obtain ⟨n, hn⟩ : ∃ n, n = (N - r) / (r + 1) := ⟨_, rfl⟩
  have hn1 : n * (r + 1) ≤ N - r := by rw [hn]; exact Nat.div_mul_le_self _ _
  have hn2 : N - r ≤ r + n * (r + 1) := by
    have := Nat.lt_div_mul_add (a := N - r) (b := r + 1) (by omega)
    rw [← hn] at this; omega
  have hmid : X (N - r) ≤ X (r + n * (r + 1)) := hX hn2
  have hxN : f x ≤ X N := by
    have h3 : σ.symm x ≤ (⟨min N N, by omega⟩ : Fin (N + 1)) := by
      rw [Fin.le_def]; have := (σ.symm x).isLt; simp only [min_self]; omega
    have h4 := hmono h3
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h4
    exact h4
  have hy0 : X 0 ≤ f y := by
    have h3 : (⟨min 0 N, by omega⟩ : Fin (N + 1)) ≤ σ.symm y := by
      rw [Fin.le_def]; simp
    have h4 := hmono h3
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h4
    exact h4
  have hR : (f x - f y) * W ≤ n + 1 := by
    have a1 : f x - f y ≤ (X N - X (N - r)) + (X (r + n * (r + 1)) - X r) + (X r - X 0) := by
      linarith
    have a2 := mul_le_mul_of_nonneg_right a1 hW0
    have a3 := hwalk n
    nlinarith
  have hcount : ((n : ℝ) + 1) * (r + 1) ≤ Fintype.card V := by
    have : (n + 1) * (r + 1) ≤ Fintype.card V := by
      have h4 : (n + 1) * (r + 1) = n * (r + 1) + (r + 1) := by ring
      omega
    exact_mod_cast this
  rcases le_or_gt (f x - f y) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg
      (mul_nonneg hA0 hW0)).trans (Nat.cast_nonneg _)
  · have a0 : 0 ≤ (f x - f y) * W := mul_nonneg hpos.le hW0
    calc (f x - f y) * (A * W) = ((f x - f y) * W) * (A) := by ring
      _ ≤ ((f x - f y) * W) * (r + 1) := mul_le_mul_of_nonneg_left hrlt.le a0
      _ ≤ (n + 1) * (r + 1) := mul_le_mul_of_nonneg_right hR (by positivity)
      _ ≤ _ := hcount

universe u

open Classical in
/-- **Clique-free graphs.** Let `r ≥ 2`. For every `ε > 0` there is `D` such that for all `δ ≥ D` and
`1 ≤ λ ≤ δ`, in every simple `K_(r+1)`-free graph with `h` vertices, minimum degree at least `δ` and
edge-connectivity at least `λ`, every effective resistance is at most
`(1 + ε) ((r - 1) / r) (h / δ) (1 / λ + 1 / max λ (δ - λ))`. -/
theorem effectiveResistance_le_cliqueFree (r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ δ lam : ℕ, D ≤ δ → 1 ≤ lam → lam ≤ δ →
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.CliqueFree (r + 1) →
        G.IsEdgeConnected lam → (∀ v, δ ≤ G.degree v) → ∀ x y : V,
          effectiveResistance G x y
            ≤ (1 + ε) * (((r : ℝ) - 1) / r) * (Fintype.card V / δ)
              * (1 / lam + 1 / max (lam : ℝ) (δ - lam)) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨t, ht⟩ : ∃ t, t = ε / (7 * (1 + ε)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht7 : (1 - 7 * t) * (1 + ε) = 1 := by rw [ht]; field_simp; ring
  have ht1 : t < 1 / 7 := by nlinarith
  let M : ℝ := 8 / (t * t ^ 2)
  have hM : M * (t * t ^ 2) = 8 := by simp only [M]; field_simp
  have hM0 : 0 < M := by simp only [M]; positivity
  have hM1 : 1 ≤ M := by
    have a1 : t * t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t, mul_pos ht0 ht0]
    have a2 : 0 < t * t ^ 2 := by positivity
    by_contra h; push Not at h; nlinarith
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * M ^ 2 / t)
  refine ⟨D, fun δ lam hδD h1 h2 V _ G hG' hG hδ x y => ?_⟩
  have hδ1 : 4 * M ^ 2 / t ≤ δ := hD.trans (by exact_mod_cast hδD)
  have h1' : (1 : ℝ) ≤ lam := by exact_mod_cast h1
  have h2' : (lam : ℝ) ≤ δ := by exact_mod_cast h2
  have hδ0 : (0 : ℝ) < δ := by linarith
  have hsmall' : 4 * M ^ 2 ≤ δ * t := by rwa [div_le_iff₀ ht0] at hδ1
  have hsmall : 4 * M ^ 2 / δ ≤ t := by rw [div_le_iff₀ hδ0]; linarith
  have hMδ : 4 * M ^ 2 ≤ δ := by nlinarith
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (1 - 2 * t) * (r / (r - 1) * δ) := ⟨_, rfl⟩
  have hr1 : (0 : ℝ) < r - 1 := by linarith
  have hA0 : 0 ≤ A := by
    rw [hAdef]; exact mul_nonneg (by linarith) (by positivity)
  have hAe : (r - 1) * A = (1 - 2 * t) * (r * δ) := by rw [hAdef]; field_simp
  have hA : ((r : ℝ) - 1) * A + M < r * (δ - t * δ) := by
    rw [hAe]
    have a1 : M < δ * t := by nlinarith
    have a2 : δ * t ≤ r * (δ * t) := by nlinarith [mul_pos hδ0 ht0]
    nlinarith
  have : Nonempty V := ⟨x⟩
  have hconn := hG.connected (by omega)
  obtain ⟨f, hf⟩ := exists_isUnitPotential hconn x y
  rw [effectiveResistance_eq hconn hf]
  have key := resistance_mul_le_of_clusters hG hδ h1 h2 two_pos ht0 (by linarith) ht0 (by linarith)
    (by rw [hM]; norm_num) hM1 hMδ hA0 (hasClusters_cliqueFree hG' hr hδ hA) hf
  have hPpos : 0 < P lam δ := by
    unfold P; exact mul_pos (by linarith) (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hbound : (1 - 7 * t) ≤ (1 - 2 * t) * ((1 - 2 * t) ^ 2 * (1 - 4 * M ^ 2 / δ)) := by
    have a1 : 1 - 4 * t ≤ (1 - 2 * t) ^ 2 := by nlinarith
    have a2 : (1 - 4 * t) * (1 - t) ≤ (1 - 2 * t) ^ 2 * (1 - 4 * M ^ 2 / δ) :=
      mul_le_mul a1 (by linarith) (by linarith) (sq_nonneg _)
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 1 - 2 * t)
    refine le_trans ?_ a3
    nlinarith [mul_pos ht0 ht0, mul_pos (mul_pos ht0 ht0) ht0]
  rw [← one_div_P (by linarith) h2']
  rcases le_or_gt (f x - f y) 0 with hneg | hpos
  · refine hneg.trans ?_
    positivity
  have e1 : (1 + ε) * (((r : ℝ) - 1) / r) * ((Fintype.card V : ℝ) / δ) * (1 / P lam δ)
      = ((1 + ε) * Fintype.card V) / (r / (r - 1) * δ * P lam δ) := by field_simp
  rw [e1, le_div_iff₀ (by positivity)]
  have hQ : 0 ≤ (f x - f y) * (r / (r - 1) * δ * P lam δ) := by positivity
  have a4 : (f x - f y) * (r / (r - 1) * δ * P lam δ) * (1 - 7 * t) ≤ Fintype.card V := by
    refine le_trans (mul_le_mul_of_nonneg_left hbound hQ) (le_trans (le_of_eq ?_) key)
    rw [hAdef]; ring
  calc (f x - f y) * (r / (r - 1) * δ * P lam δ)
      = ((f x - f y) * (r / (r - 1) * δ * P lam δ) * (1 - 7 * t)) * (1 + ε) := by
        rw [mul_assoc _ (1 - 7 * t), ht7, mul_one]
    _ ≤ Fintype.card V * (1 + ε) := by gcongr
    _ = _ := by ring

open Classical in
/-- **Triangle-free graphs:** the bound for all graphs is halved. -/
theorem effectiveResistance_le_triangleFree (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ δ lam : ℕ, D ≤ δ → 1 ≤ lam → lam ≤ δ →
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
        G.IsEdgeConnected lam → (∀ v, δ ≤ G.degree v) → ∀ x y : V,
          effectiveResistance G x y
            ≤ (1 + ε) * (Fintype.card V / (2 * δ)) * (1 / lam + 1 / max (lam : ℝ) (δ - lam)) := by
  obtain ⟨D, hD⟩ := effectiveResistance_le_cliqueFree.{u} 2 le_rfl ε hε
  refine ⟨D, fun δ lam h0 h1 h2 V _ G h3 h4 h5 x y => ?_⟩
  refine (hD δ lam h0 h1 h2 V G h3 h4 h5 x y).trans (le_of_eq ?_)
  push_cast; ring

open Classical in
/-- **Graphs without a cycle of length four.** For every `ε > 0` there is `D` such that for all
`δ ≥ D` and `1 ≤ λ ≤ δ`, in every such simple graph with `h` vertices, minimum degree at least `δ`
and edge-connectivity at least `λ`, every effective resistance is at most
`(1 + ε) (h / δ ^ 2) (1 / λ + 1 / max λ (δ - λ))`. -/
theorem effectiveResistance_le_fourCycleFree (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ δ lam : ℕ, D ≤ δ → 1 ≤ lam → lam ≤ δ →
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), FourCycleFree G →
        G.IsEdgeConnected lam → (∀ v, δ ≤ G.degree v) → ∀ x y : V,
          effectiveResistance G x y
            ≤ (1 + ε) * (Fintype.card V / (δ : ℝ) ^ 2)
              * (1 / lam + 1 / max (lam : ℝ) (δ - lam)) := by
  obtain ⟨t, ht⟩ : ∃ t, t = ε / (9 * (1 + ε)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht9 : (1 - 9 * t) * (1 + ε) = 1 := by rw [ht]; field_simp; ring
  have ht1 : t < 1 / 9 := by nlinarith
  let M : ℝ := 8 / (t * t ^ 2)
  have hM : M * (t * t ^ 2) = 8 := by simp only [M]; field_simp
  have hM0 : 0 < M := by simp only [M]; positivity
  have hM1 : 1 ≤ M := by
    have a1 : t * t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t, mul_pos ht0 ht0]
    have a2 : 0 < t * t ^ 2 := by positivity
    by_contra h; push Not at h; nlinarith
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * M ^ 2 / t)
  refine ⟨D, fun δ lam hδD h1 h2 V _ G hG' hG hδ x y => ?_⟩
  have hδ1 : 4 * M ^ 2 / t ≤ δ := hD.trans (by exact_mod_cast hδD)
  have h1' : (1 : ℝ) ≤ lam := by exact_mod_cast h1
  have h2' : (lam : ℝ) ≤ δ := by exact_mod_cast h2
  have hδ0 : (0 : ℝ) < δ := by linarith
  have hsmall' : 4 * M ^ 2 ≤ δ * t := by rwa [div_le_iff₀ ht0] at hδ1
  have hsmall : 4 * M ^ 2 / δ ≤ t := by rw [div_le_iff₀ hδ0]; linarith
  have hMδ : 4 * M ^ 2 ≤ δ := by nlinarith
  have hMt : M ≤ δ * t / 4 := by nlinarith
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (1 - 4 * t) * (δ : ℝ) ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAdef]; exact mul_nonneg (by linarith) (by positivity)
  have hA : A < ((1 - t) * δ - M) * ((1 - t) * δ - 1) := by
    have a1 : (1 - t - t / 4) * δ ≤ (1 - t) * δ - M := by linarith
    have a2 : (1 - t - t / 4) * δ ≤ (1 - t) * δ - 1 := by linarith
    have a3 : 0 ≤ (1 - t - t / 4) * δ := mul_nonneg (by linarith) hδ0.le
    refine lt_of_lt_of_le ?_ (mul_le_mul a1 a2 a3 (a3.trans a1))
    rw [hAdef]
    have a4 : 1 - 4 * t < (1 - t - t / 4) ^ 2 := by nlinarith
    have a5 : (0 : ℝ) < (δ : ℝ) ^ 2 := by positivity
    calc (1 - 4 * t) * (δ : ℝ) ^ 2 < (1 - t - t / 4) ^ 2 * (δ : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right a4 a5
      _ = _ := by ring
  have h1t : 1 ≤ (1 - t) * δ := by nlinarith
  have : Nonempty V := ⟨x⟩
  have hconn := hG.connected (by omega)
  obtain ⟨f, hf⟩ := exists_isUnitPotential hconn x y
  rw [effectiveResistance_eq hconn hf]
  have key := resistance_mul_le_of_clusters hG hδ h1 h2 two_pos ht0 (by linarith) ht0 (by linarith)
    (by rw [hM]; norm_num) hM1 hMδ hA0 (hasClusters_fourCycleFree hG' hδ h1t hA) hf
  have hPpos : 0 < P lam δ := by
    unfold P; exact mul_pos (by linarith) (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hbound : (1 - 9 * t) ≤ (1 - 4 * t) * ((1 - 2 * t) ^ 2 * (1 - 4 * M ^ 2 / δ)) := by
    have a1 : 1 - 4 * t ≤ (1 - 2 * t) ^ 2 := by nlinarith
    have a2 : (1 - 4 * t) * (1 - t) ≤ (1 - 2 * t) ^ 2 * (1 - 4 * M ^ 2 / δ) :=
      mul_le_mul a1 (by linarith) (by linarith) (sq_nonneg _)
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 1 - 4 * t)
    refine le_trans ?_ a3
    nlinarith [mul_pos ht0 ht0, mul_pos (mul_pos ht0 ht0) ht0]
  rw [← one_div_P (by linarith) h2']
  rcases le_or_gt (f x - f y) 0 with hneg | hpos
  · refine hneg.trans ?_
    positivity
  have e1 : (1 + ε) * ((Fintype.card V : ℝ) / (δ : ℝ) ^ 2) * (1 / P lam δ)
      = ((1 + ε) * Fintype.card V) / ((δ : ℝ) ^ 2 * P lam δ) := by field_simp
  rw [e1, le_div_iff₀ (by positivity)]
  have hQ : 0 ≤ (f x - f y) * ((δ : ℝ) ^ 2 * P lam δ) := by positivity
  have a4 : (f x - f y) * ((δ : ℝ) ^ 2 * P lam δ) * (1 - 9 * t) ≤ Fintype.card V := by
    refine le_trans (mul_le_mul_of_nonneg_left hbound hQ) (le_trans (le_of_eq ?_) key)
    rw [hAdef]; ring
  calc (f x - f y) * ((δ : ℝ) ^ 2 * P lam δ)
      = ((f x - f y) * ((δ : ℝ) ^ 2 * P lam δ) * (1 - 9 * t)) * (1 + ε) := by
        rw [mul_assoc _ (1 - 9 * t), ht9, mul_one]
    _ ≤ Fintype.card V * (1 + ε) := by gcongr
    _ = _ := by ring

end CliqueFreeBound

#print axioms CliqueFreeBound.effectiveResistance_le_cliqueFree
#print axioms CliqueFreeBound.effectiveResistance_le_triangleFree
#print axioms CliqueFreeBound.effectiveResistance_le_fourCycleFree
