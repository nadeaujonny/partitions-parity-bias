import CliqueFreeSharp
import Mathlib.Combinatorics.SimpleGraph.Extremal.ErdosStoneSimonovits

/-!
# An Erdős–Stone type theorem for effective resistance

Let `F` be a finite graph of chromatic number `r + 1 ≥ 3`. For simple `F`-free graphs with `h`
vertices, minimum degree at least `δ` and edge-connectivity at least `λ`, `1 ≤ λ ≤ δ`, the largest
effective resistance is
`(1 + o(1)) * ((r - 1) / r) * (h / δ) * (1 / λ + 1 / max λ (δ - λ))` for `δ → ∞`.
This is Theorem 2 of the note `resistance-forbidden-subgraphs.pdf` for resistances and one graph `F`.

* `hasClusters_free`: the new step. A stretch of the potential that contains a cluster contains an
  `F`-free subgraph of minimum degree close to `δ`, so by the Erdős–Stone theorem (in Mathlib, minimum
  degree version) it has at least about `r / (r - 1) * δ` vertices.
* `effectiveResistance_le_free`: the upper bound, if `F` is `(r + 1)`-colourable.
* `exists_large_resistance_free`: the constant is best possible, if `F` is not `r`-colourable.
-/

open Finset SimpleGraph Matrix

namespace CliqueFreeBound

open ResistanceBound DegreeBound

universe u v

open Classical in
/-- The Erdős–Stone theorem for an `(r + 1)`-colourable graph `F` and graphs on arbitrary types. -/
lemma exists_threshold {W : Type v} [Finite W] (F : SimpleGraph W) (r : ℕ) (_hr : 1 ≤ r)
    (hF : F.Colorable (r + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (U : Type u) [Fintype U] (G : SimpleGraph U), N₀ ≤ Fintype.card U →
      (∀ v, (1 - 1 / (r : ℝ) + ε) * Fintype.card U ≤ G.degree v) → F.IsContained G := by
  have := Fintype.ofFinite W
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (eventually_completeEquipartiteGraph_isContained_of_minDegree hε r (Fintype.card W))
  refine ⟨N + 1, Nat.succ_pos _, fun U _ G hU hG => ?_⟩
  obtain ⟨C⟩ := hF
  have h1 : F.IsContained (completeEquipartiteGraph (r + 1) (Fintype.card W)) :=
    isContained_completeEquipartiteGraph_of_colorable C _ fun c => Fintype.card_subtype_le _
  let e : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  let f : G.comap e ≃g G := Iso.comap e G
  have hne : Nonempty U := Fintype.card_pos_iff.1 (by omega)
  have hne' : Nonempty (Fin (Fintype.card U)) := ⟨⟨0, by omega⟩⟩
  have h2 : (1 - 1 / (r : ℝ) + ε) * (Fintype.card U : ℕ) ≤ ((G.comap e).minDegree : ℝ) := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [f.minDegree_eq, hv]; exact hG v
  have h3 := hN (Fintype.card U) (by omega) (G := G.comap e) h2
  exact h1.trans (h3.trans ⟨f.toCopy⟩)

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Cluster lemma.** `F`-free graphs have clusters of about `r / (r - 1) * δ` vertices: grow the
neighbourhood of `v₀` in the potential until it grows by less than `t δ` vertices; without the light
vertices it induces an `F`-free graph of minimum degree at least `(1 - 3 t) δ`. -/
lemma hasClusters_free {W : Type v} {F : SimpleGraph W} {r δ J N₀ : ℕ} (hG : F.Free G)
    (hδ : ∀ v, δ ≤ G.degree v) {t A M : ℝ} (ht : 0 < t) (ht1 : t < 1 / 4) (hJ : 2 ≤ J * t)
    (hN₀ : 0 < N₀ ∧ ∀ (U : Type u) [Fintype U] (G : SimpleGraph U), N₀ ≤ Fintype.card U →
      (∀ v, (1 - 1 / (r : ℝ) + t) * Fintype.card U ≤ (letI := Classical.decRel G.Adj; G.degree v)) →
        F.IsContained G)
    (hM : M ≤ t * δ) (hN : N₀ ≤ (1 - 3 * t) * δ) (hA : (1 - 1 / (r : ℝ) + t) * A ≤ (1 - 3 * t) * δ)
    (hA2 : A ≤ 2 * δ) (hr0 : 0 ≤ 1 - 1 / (r : ℝ) + t) :
    HasClusters G ((J : ℝ) + 1) (t * δ) A M := by
  classical
  intro φ η v₀ S hη hv hL hS
  by_contra hc
  push Not at hc
  have hδ0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have hnear : ∀ u, u ∉ light G φ η (t * δ) → (1 - t) * δ ≤ (near G φ η u).card := by
    intro u hu
    have h1 : ((far G φ η u).card : ℝ) < t * δ := by
      by_contra h; exact hu (mem_filter.2 ⟨mem_univ _, not_lt.1 h⟩)
    have h2 : ((near G φ η u).card : ℝ) + (far G φ η u).card = G.degree u := by
      exact_mod_cast card_near_add_far φ η u
    have h3 : (δ : ℝ) ≤ G.degree u := by exact_mod_cast hδ u
    linarith
  let T : ℕ → Finset V := fun j => univ.filter fun w => |φ w - φ v₀| < j * η
  have hT : ∀ j w, w ∈ T j ↔ |φ w - φ v₀| < j * η := fun j w => by simp [T]
  have hTS : ∀ j, j ≤ J + 1 → T j ⊆ S := fun j hj w hw => hS w (((hT j w).1 hw).trans_le (by
    have : (j : ℝ) ≤ J + 1 := by exact_mod_cast hj
    gcongr))
  have hgrow : ∀ j u, u ∈ T j → near G φ η u ⊆ T (j + 1) := fun j u hu w hw => by
    rw [hT] at hu ⊢
    have h1 := (mem_filter.1 hw).2.2
    push_cast
    rw [abs_lt] at h1 hu ⊢
    constructor <;> linarith [h1.1, h1.2, hu.1, hu.2]
  have hv0 : ∀ j, 1 ≤ j → v₀ ∈ T j := fun j hj => by
    rw [hT, sub_self, abs_zero]
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    positivity
  have hT1 : (1 - t) * δ ≤ (T 1).card := by
    refine (hnear v₀ hv).trans ?_
    exact_mod_cast card_le_card fun w hw => by
      have h1 := (mem_filter.1 hw).2.2
      rw [hT, abs_sub_comm]; simpa using h1
  -- the neighbourhood stops growing
  obtain ⟨j, hj1, hjJ, hj⟩ : ∃ j, 1 ≤ j ∧ j ≤ J ∧ ((T (j + 1)).card : ℝ) ≤ (T j).card + t * δ := by
    by_contra hno
    push Not at hno
    have hind : ∀ k : ℕ, k ≤ J → (1 - t) * δ + k * (t * δ) ≤ (T (k + 1)).card := by
      intro k
      induction k with
      | zero => intro _; simpa using hT1
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hno (k + 1) (by omega) hk
        push_cast; linarith
    have h1 := hind J le_rfl
    have h2 : ((T (J + 1)).card : ℝ) ≤ S.card := by exact_mod_cast card_le_card (hTS (J + 1) le_rfl)
    have h3 : 2 * (δ : ℝ) ≤ J * (t * δ) := by
      calc 2 * (δ : ℝ) ≤ (J * t) * δ := by gcongr
        _ = _ := by ring
    have h4 : 0 < (N₀ : ℝ) := by exact_mod_cast hN₀.1
    have h5 : 0 < (1 - t) * (δ : ℝ) := by nlinarith
    linarith
  let U : Finset V := T j \ light G φ η (t * δ)
  have hU : ∀ u ∈ U, (1 - 3 * t) * δ ≤ ((near G φ η u ∩ U).card : ℝ) := by
    intro u hu
    have h1 := mem_sdiff.1 hu
    have h2 : near G φ η u ⊆ (near G φ η u ∩ U) ∪ ((T (j + 1) \ T j) ∪ light G φ η (t * δ)) := by
      intro w hw
      by_cases h3 : w ∈ light G φ η (t * δ)
      · exact mem_union_right _ (mem_union_right _ h3)
      · by_cases h4 : w ∈ T j
        · exact mem_union_left _ (mem_inter.2 ⟨hw, mem_sdiff.2 ⟨h4, h3⟩⟩)
        · exact mem_union_right _ (mem_union_left _ (mem_sdiff.2 ⟨hgrow j u h1.1 hw, h4⟩))
    have h3 : (near G φ η u).card ≤ (near G φ η u ∩ U).card + ((T (j + 1) \ T j).card
        + (light G φ η (t * δ)).card) :=
      (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have h4 : T j ⊆ T (j + 1) := fun w hw => by
      rw [hT] at hw ⊢; push_cast; linarith
    have h5 : ((T (j + 1) \ T j).card : ℝ) + (T j).card = (T (j + 1)).card := by
      exact_mod_cast card_sdiff_add_card_eq_card h4
    have h6 : ((near G φ η u).card : ℝ) ≤ (near G φ η u ∩ U).card + ((T (j + 1) \ T j).card
        + (light G φ η (t * δ)).card) := by exact_mod_cast h3
    linarith [hnear u h1.2]
  have hUA : (U.card : ℝ) ≤ A := le_trans (by
    exact_mod_cast card_le_card (sdiff_subset.trans (hTS j (by omega)))) hc
  have hUN : N₀ ≤ U.card := by
    have h1 := hU v₀ (mem_sdiff.2 ⟨hv0 j hj1, hv⟩)
    have h2 : ((near G φ η v₀ ∩ U).card : ℝ) ≤ U.card := by
      exact_mod_cast card_le_card inter_subset_right
    exact_mod_cast hN.trans (h1.trans h2)
  have hcard : Fintype.card (U : Set V) = U.card := by simp
  refine hG ((hN₀.2 (U : Set V) (G.induce (U : Set V)) (by rw [hcard]; exact hUN) fun u => ?_).trans
    ⟨(Embedding.induce (U : Set V)).toCopy⟩)
  rw [hcard]
  refine (mul_le_mul_of_nonneg_left hUA hr0).trans (hA.trans ((hU u u.2).trans ?_))
  have h1 : near G φ η u ∩ U ⊆
      ((G.induce (U : Set V)).neighborFinset u).map (Function.Embedding.subtype _) := by
    intro w hw
    have h2 := mem_inter.1 hw
    rw [mem_map]
    refine ⟨⟨w, h2.2⟩, ?_, rfl⟩
    rw [mem_neighborFinset]
    exact (mem_filter.1 h2.1).2.1
  have h2 := card_le_card h1
  rw [card_map, card_neighborFinset_eq_degree] at h2
  refine le_trans ((Nat.cast_le (α := ℝ)).2 h2) (le_of_eq ?_)
  congr!

set_option maxHeartbeats 2000000 in
open Classical in
/-- **Erdős–Stone type theorem for resistance, upper bound.** Let `r ≥ 2` and let `F` be a finite
`(r + 1)`-colourable graph. For every `ε > 0` there is `D` such that for all `δ ≥ D` and `1 ≤ λ ≤ δ`,
in every simple `F`-free graph with `h` vertices, minimum degree at least `δ` and edge-connectivity at
least `λ`, every effective resistance is at most
`(1 + ε) ((r - 1) / r) (h / δ) (1 / λ + 1 / max λ (δ - λ))`. -/
theorem effectiveResistance_le_free {W : Type v} [Finite W] (F : SimpleGraph W) (r : ℕ)
    (hr : 2 ≤ r) (hF : F.Colorable (r + 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ δ lam : ℕ, D ≤ δ → 1 ≤ lam → lam ≤ δ →
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), F.Free G →
        G.IsEdgeConnected lam → (∀ v, δ ≤ G.degree v) → ∀ x y : V,
          effectiveResistance G x y
            ≤ (1 + ε) * (((r : ℝ) - 1) / r) * (Fintype.card V / δ)
              * (1 / lam + 1 / max (lam : ℝ) (δ - lam)) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨t, ht⟩ : ∃ t, t = ε / (16 * (1 + ε)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht16 : (1 - 16 * t) * (1 + ε) = 1 := by rw [ht]; field_simp; ring
  have ht1 : t < 1 / 16 := by nlinarith
  obtain ⟨J, hJ⟩ := exists_nat_ge (2 / t)
  have hJ2 : 2 ≤ J * t := by rwa [div_le_iff₀ ht0] at hJ
  obtain ⟨N₀, hN₀⟩ := exists_threshold F r (by omega) hF ht0
  let M : ℝ := 2 * ((J : ℝ) + 1) ^ 2 / (t * t ^ 2)
  have hM : M * (t * t ^ 2) = 2 * ((J : ℝ) + 1) ^ 2 := by simp only [M]; field_simp
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hM0 : 0 < M := by simp only [M]; positivity
  have hM1 : 1 ≤ M := by
    have a1 : t * t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t, mul_pos ht0 ht0]
    have a2 : 0 < t * t ^ 2 := by positivity
    by_contra h; push Not at h; nlinarith
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * M ^ 2 / t + 2 * N₀)
  refine ⟨D, fun δ lam hδD h1 h2 V _ G hG' hG hδ x y => ?_⟩
  have hδ1 : 4 * M ^ 2 / t ≤ δ := by
    have : (D : ℝ) ≤ δ := by exact_mod_cast hδD
    have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    linarith
  have hδN : 2 * (N₀ : ℝ) ≤ δ := by
    have : (D : ℝ) ≤ δ := by exact_mod_cast hδD
    have : 0 ≤ 4 * M ^ 2 / t := by positivity
    linarith
  have h1' : (1 : ℝ) ≤ lam := by exact_mod_cast h1
  have h2' : (lam : ℝ) ≤ δ := by exact_mod_cast h2
  have hδ0 : (0 : ℝ) < δ := by linarith
  have hsmall' : 4 * M ^ 2 ≤ δ * t := by rwa [div_le_iff₀ ht0] at hδ1
  have hsmall : 4 * M ^ 2 / δ ≤ t := by rw [div_le_iff₀ hδ0]; linarith
  have hMδ : 4 * M ^ 2 ≤ δ := by nlinarith
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (1 - 8 * t) * (r / (r - 1) * δ) := ⟨_, rfl⟩
  have hr1 : (0 : ℝ) < r - 1 := by linarith
  have hA0 : 0 ≤ A := by
    rw [hAdef]; exact mul_nonneg (by linarith) (by positivity)
  have hAe : (r - 1) * A = (1 - 8 * t) * (r * δ) := by rw [hAdef]; field_simp
  have hMt : M ≤ t * δ := by nlinarith
  have hrr : (r : ℝ) / (r - 1) ≤ 2 := by rw [div_le_iff₀ hr1]; linarith
  have hA2 : A ≤ 2 * δ := by
    rw [hAdef]
    have a1 : (r : ℝ) / (r - 1) * δ ≤ 2 * δ := by gcongr
    have a2 : 0 ≤ (r : ℝ) / (r - 1) * δ := by positivity
    nlinarith
  have hA : (1 - 1 / (r : ℝ) + t) * A ≤ (1 - 3 * t) * δ := by
    have a1 : (1 - 1 / (r : ℝ)) * A = (1 - 8 * t) * δ := by
      rw [hAdef]; field_simp
    nlinarith
  have : Nonempty V := ⟨x⟩
  have hconn := hG.connected (by omega)
  obtain ⟨f, hf⟩ := exists_isUnitPotential hconn x y
  rw [effectiveResistance_eq hconn hf]
  have key := resistance_mul_le_of_clusters hG hδ h1 h2 (by positivity) ht0 (by linarith) ht0 (by linarith)
    hM hM1 hMδ hA0
    (hasClusters_free hG' hδ ht0 (by linarith) hJ2 hN₀ hMt (by nlinarith) hA hA2 (by
      have : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith)) hf
  have hPpos : 0 < P lam δ := by
    unfold P; exact mul_pos (by linarith) (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hbound : (1 - 16 * t) ≤ (1 - 8 * t) * ((1 - 2 * t) ^ 2 * (1 - 4 * M ^ 2 / δ)) := by
    have a1 : 1 - 4 * t ≤ (1 - 2 * t) ^ 2 := by nlinarith
    have a2 : (1 - 4 * t) * (1 - t) ≤ (1 - 2 * t) ^ 2 * (1 - 4 * M ^ 2 / δ) :=
      mul_le_mul a1 (by linarith) (by linarith) (sq_nonneg _)
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 1 - 8 * t)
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
  have a4 : (f x - f y) * (r / (r - 1) * δ * P lam δ) * (1 - 16 * t) ≤ Fintype.card V := by
    refine le_trans (mul_le_mul_of_nonneg_left hbound hQ) (le_trans (le_of_eq ?_) key)
    rw [hAdef]; ring
  calc (f x - f y) * (r / (r - 1) * δ * P lam δ)
      = ((f x - f y) * (r / (r - 1) * δ * P lam δ) * (1 - 16 * t)) * (1 + ε) := by
        rw [mul_assoc _ (1 - 16 * t), ht16, mul_one]
    _ ≤ Fintype.card V * (1 + ε) := by gcongr
    _ = _ := by ring

open Classical in
/-- **Erdős–Stone type theorem for resistance, sharpness.** Let `r ≥ 2`, let `F` be a graph that is
not `r`-colourable, and `1 ≤ λ ≤ δ ≤ (r - 1) q`. For every `n` there is a simple `F`-free graph with
`(n + 1) r q + n` vertices, minimum degree at least `δ` and edge-connectivity at least `λ` in which
two vertices have resistance at least `n (1 / λ + 1 / max λ (δ - λ))`. -/
theorem exists_large_resistance_free {W : Type v} (F : SimpleGraph W) (r q n δ lam : ℕ) (hr : 2 ≤ r)
    (hF : ¬ F.Colorable r) (h1 : 1 ≤ lam) (h2 : lam ≤ δ) (hq : δ ≤ (r - 1) * q) :
    ∃ G : SimpleGraph (HVtx n (Fin r × Fin q)), F.Free G ∧
      G.IsEdgeConnected lam ∧ (∀ v, δ ≤ G.degree v) ∧
      Fintype.card (HVtx n (Fin r × Fin q)) = (n + 1) * (r * q) + n ∧
      ∃ x y, (n : ℝ) * (1 / lam + 1 / max (lam : ℝ) (δ - lam)) ≤ effectiveResistance G x y := by
  obtain ⟨G, hc, -, h3, h4, h5, h6⟩ := exists_large_resistance_cliqueFree r q n δ lam hr h1 h2 hq
  exact ⟨G, fun ⟨f⟩ => hF (hc.of_hom f.toHom), h3, h4, h5, h6⟩

end CliqueFreeBound

#print axioms CliqueFreeBound.effectiveResistance_le_free
#print axioms CliqueFreeBound.exists_large_resistance_free
