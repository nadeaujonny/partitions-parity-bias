import ResistanceBound

/-!
# Effective resistance, minimum degree and edge-connectivity

`G` is a simple graph with `h` vertices, minimum degree at least `δ` and edge-connectivity at
least `λ`, `1 ≤ λ ≤ δ`; every edge is a unit resistor. We prove the upper bound of Theorem 1 of the
note `resistance-connectivity-degree.pdf` (general case, not the regular case): for `δ → ∞`,
uniformly in `λ`, `h` and `G`, every effective resistance is at most
`(1 + o(1)) * (h / δ) * (1 / λ + 1 / max λ (δ - λ))`.

* `resistance_mul_le_explicit`: an explicit inequality.
* `effectiveResistance_le_asymptotic`: the statement above with `ε` and a threshold for `δ`.
* `effectiveResistance_le_two_div_sq`: at most `(1 + ε) * 2 h / λ ^ 2` for `λ`-edge-connected graphs.
-/

open Finset SimpleGraph Matrix

namespace DegreeBound

open ResistanceBound

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- Energy of `f`: the sum of `(f u - f v) ^ 2` over the edges `uv`. -/
noncomputable def energy (f : V → ℝ) : ℝ :=
  (∑ u, ∑ v, if G.Adj u v then (f u - f v) ^ 2 else 0) / 2

/-! ### Sums over ordered pairs of adjacent vertices -/

lemma split_sum (S : Finset V) (h : V → V → ℝ) (hs : ∀ u v, h u v = h v u) :
    ∑ u, ∑ v, h u v = ∑ u ∈ S, ∑ v ∈ S, h u v + 2 * ∑ u ∈ S, ∑ v ∈ Sᶜ, h u v
      + ∑ u ∈ Sᶜ, ∑ v ∈ Sᶜ, h u v := by
  have h1 : ∀ u, ∑ v, h u v = ∑ v ∈ S, h u v + ∑ v ∈ Sᶜ, h u v := fun u =>
    (sum_add_sum_compl S _).symm
  have h2 : ∑ u ∈ Sᶜ, ∑ v ∈ S, h u v = ∑ u ∈ S, ∑ v ∈ Sᶜ, h u v := by
    rw [sum_comm]; exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => hs _ _
  rw [← sum_add_sum_compl S fun u => ∑ v, h u v, sum_congr rfl fun u _ => h1 u,
    sum_congr (s₁ := Sᶜ) rfl fun u _ => h1 u, sum_add_distrib, sum_add_distrib, h2]
  ring

/-- Number of neighbours of `u` in `B`. -/
def nb (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (B : Finset V) : ℝ :=
  ∑ v ∈ B, if G.Adj u v then (1 : ℝ) else 0

lemma nb_compl_ge {δ : ℕ} (hδ : ∀ v, δ ≤ G.degree v) (u : V) (A : Finset V) :
    (δ : ℝ) - A.card ≤ nb G u Aᶜ := by
  have h1 : ∑ v, (if G.Adj u v then (1 : ℝ) else 0) = G.degree u := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    simp
  have h2 := sum_add_sum_compl A fun v => if G.Adj u v then (1 : ℝ) else 0
  have h3 : ∑ v ∈ A, (if G.Adj u v then (1 : ℝ) else 0) ≤ A.card := by
    calc _ ≤ ∑ v ∈ A, (1 : ℝ) := sum_le_sum fun v _ => by split_ifs <;> norm_num
      _ = _ := by simp
  have h4 : (δ : ℝ) ≤ G.degree u := by exact_mod_cast hδ u
  unfold nb; linarith

/-- The energy is at least the part between two disjoint sets. -/
lemma energy_ge_between (f : V → ℝ) (A B : Finset V) (hAB : Disjoint A B) :
    ∑ u ∈ A, ∑ v ∈ B, (if G.Adj u v then (f u - f v) ^ 2 else 0) ≤ energy G f := by
  have hnn : ∀ u v, 0 ≤ (if G.Adj u v then (f u - f v) ^ 2 else 0) := fun u v => by
    split_ifs <;> positivity
  have hB : B ⊆ Aᶜ := fun v hv => mem_compl.2 fun h => (disjoint_left.1 hAB h) hv
  have h1 := split_sum A (fun u v => if G.Adj u v then (f u - f v) ^ 2 else 0) fun u v => by
    simp only [G.adj_comm u v]; split_ifs <;> ring
  have h2 : ∑ u ∈ A, ∑ v ∈ B, (if G.Adj u v then (f u - f v) ^ 2 else 0)
      ≤ ∑ u ∈ A, ∑ v ∈ Aᶜ, (if G.Adj u v then (f u - f v) ^ 2 else 0) :=
    sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg hB fun v _ _ => hnn u v
  have h3 : 0 ≤ ∑ u ∈ A, ∑ v ∈ A, (if G.Adj u v then (f u - f v) ^ 2 else 0) :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => hnn u v
  have h4 : 0 ≤ ∑ u ∈ Aᶜ, ∑ v ∈ Aᶜ, (if G.Adj u v then (f u - f v) ^ 2 else 0) :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => hnn u v
  unfold energy; linarith

/-- If every value on `A` differs from every value on `B` by at least `η`, and every vertex of `A`
has at least `t` neighbours in `B`, then the energy is at least `|A| t η²`. -/
lemma energy_ge_card (f : V → ℝ) (A B : Finset V) (hAB : Disjoint A B) {t η : ℝ} (hη : 0 ≤ η)
    (ht : ∀ u ∈ A, t ≤ nb G u B) (hd : ∀ u ∈ A, ∀ v ∈ B, η ≤ |f u - f v|) :
    A.card * (t * η ^ 2) ≤ energy G f := by
  refine le_trans ?_ (energy_ge_between f A B hAB)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun u hu => ?_
  calc t * η ^ 2 ≤ nb G u B * η ^ 2 := by gcongr; exact ht u hu
    _ = ∑ v ∈ B, if G.Adj u v then η ^ 2 else 0 := by
        unfold nb; rw [sum_mul]; exact sum_congr rfl fun v _ => by split_ifs <;> ring
    _ ≤ _ := sum_le_sum fun v hv => by
        split_ifs
        · rw [← sq_abs (f u - f v)]; exact pow_le_pow_left₀ hη (hd u hu v hv) 2
        · exact le_rfl

/-! ### Co-area inequality -/

/-- In a `λ`-edge-connected graph the total variation of `g` over the edges is at least `λ` times
the difference of any two values. -/
lemma coarea {lam : ℕ} (hG : G.IsEdgeConnected lam) (g : V → ℝ) (x y : V) :
    2 * lam * (g x - g y) ≤ ∑ u, ∑ v, if G.Adj u v then |g u - g v| else 0 := by
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card V = M + 1 := ⟨Fintype.card V - 1, by omega⟩
  let e : Fin (M + 1) ≃ V := (Fintype.equivFinOfCardEq hM).symm
  let σ : Fin (M + 1) ≃ V := (Tuple.sort (g ∘ e)).trans e
  have hmono : Monotone (g ∘ σ) := Tuple.monotone_sort (g ∘ e)
  set F := univ.filter fun p : Fin (M + 1) × Fin (M + 1) => p.1 < p.2 ∧ G.Adj (σ p.1) (σ p.2)
    with hF
  let h : Fin (M + 1) × Fin (M + 1) → ℝ := fun p =>
    if G.Adj (σ p.1) (σ p.2) then |g (σ p.1) - g (σ p.2)| else 0
  have h1 : (∑ u : V, ∑ v : V, if G.Adj u v then |g u - g v| else 0) = ∑ p, h p := by
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp σ]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ]
  have h2 : ∀ p, h p = (if p.1 < p.2 then h p else 0) + (if p.2 < p.1 then h p else 0) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with hp | hp | hp
    · simp [hp, hp.not_gt]
    · simp [h, hp]
    · simp [hp, hp.not_gt]
  have h3 : ∑ p, (if p.2 < p.1 then h p else 0) = ∑ p, (if p.1 < p.2 then h p else 0) := by
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin (M + 1)) (Fin (M + 1)))]
    refine sum_congr rfl fun p _ => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, h, G.adj_comm (σ p.2),
      abs_sub_comm (g (σ p.2))]
  have h4 : ∑ p ∈ F, (g (σ p.2) - g (σ p.1)) = ∑ p, (if p.1 < p.2 then h p else 0) := by
    rw [hF, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 < p.2
    · have hm : g (σ p.1) ≤ g (σ p.2) := hmono hp.le
      by_cases ha : G.Adj (σ p.1) (σ p.2)
      · simp only [h, hp, ha, and_self, if_true]
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      · simp [h, ha]
    · simp [hp]
  have h5 : (lam : ℝ) * (g (σ (Fin.last M)) - g (σ 0)) ≤ ∑ p ∈ F, (g (σ p.2) - g (σ p.1)) := by
    have ht := telescope (g ∘ σ) 0 (Fin.last M) (Fin.zero_le _)
    simp only [Function.comp_apply] at ht
    rw [ht, mul_sum]
    have h6 : ∑ p ∈ F, (g (σ p.2) - g (σ p.1)) = ∑ p ∈ F, ∑ k : Fin M,
        if p.1.val ≤ k.val ∧ k.val < p.2.val then g (σ k.succ) - g (σ k.castSucc) else 0 :=
      sum_congr rfl fun p hp => telescope (g ∘ σ) p.1 p.2 (mem_filter.1 hp).2.1.le
    rw [h6, sum_comm]
    refine sum_le_sum fun k _ => ?_
    have hk : 0 ≤ g (σ k.succ) - g (σ k.castSucc) :=
      sub_nonneg.2 (hmono (Fin.castSucc_lt_succ).le)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : (lam : ℝ) ≤ (F.filter fun p => p.1.val ≤ k.val ∧ k.val < p.2.val).card := by
      exact_mod_cast cut_card hG σ k
    have : (0 : Fin (M + 1)).val ≤ k.val ∧ k.val < (Fin.last M).val := by
      simp
    rw [if_pos this]
    exact mul_le_mul_of_nonneg_right hc hk
  have hx : g x ≤ g (σ (Fin.last M)) := by
    have := hmono (Fin.le_last (σ.symm x)); simpa using this
  have hy : g (σ 0) ≤ g y := by
    have := hmono (Fin.zero_le (σ.symm y)); simpa using this
  have hl : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  have h7 : (lam : ℝ) * (g x - g y) ≤ lam * (g (σ (Fin.last M)) - g (σ 0)) :=
    mul_le_mul_of_nonneg_left (by linarith) hl
  rw [h1, sum_congr rfl fun p _ => h2 p, sum_add_distrib, h3, ← h4]
  linarith

/-! ### A few vertices between two clusters -/

/-- The scalar inequality behind the lemma on light vertices: complete the square. -/
lemma scalar {p a b s l : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (hs : 0 < s) (hab : s ≤ a + b)
    (hb : 0 ≤ b) (hl : 0 ≤ l) (hls : l ≤ s) :
    min b l * (1 - l / s) ≤ a * p ^ 2 + b * (1 - p) ^ 2 := by
  set c := min b l
  have hcb : c ≤ b := min_le_left _ _
  have hcl : c ≤ l := min_le_right _ _
  have hc : 0 ≤ c := le_min hb hl
  have h1 : s * p ^ 2 + c * (1 - 2 * p) ≤ a * p ^ 2 + b * (1 - p) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sq_nonneg p),
      mul_nonneg (sub_nonneg.2 hcb) (by linarith : (0 : ℝ) ≤ 1 - 2 * p)]
  have h2 : s * p ^ 2 + c * (1 - 2 * p) = s * (p - c / s) ^ 2 + c * (1 - c / s) := by
    field_simp; ring
  have h3 : c * (1 - l / s) ≤ c * (1 - c / s) := by gcongr
  have h4 : 0 ≤ s * (p - c / s) ^ 2 := by positivity
  linarith

/-- The function used with the co-area inequality for large `λ`. -/
noncomputable def H (t : ℝ) : ℝ := if t ≤ 1 / 2 then t ^ 2 else 1 / 2 - (1 - t) ^ 2

lemma H_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ H t ∧ H t ≤ 1 / 2 := by
  unfold H; split_ifs with h
  · constructor <;> nlinarith
  · push Not at h; constructor <;> nlinarith

lemma H_le {t : ℝ} : H t ≤ t ^ 2 := by
  unfold H; split_ifs with h
  · exact le_rfl
  · nlinarith [sq_nonneg (2 * t - 1)]

lemma H_ge {t : ℝ} : 1 / 2 - H t ≤ (1 - t) ^ 2 := by
  unfold H; split_ifs with h
  · nlinarith [sq_nonneg (2 * t - 1)]
  · linarith

lemma H_zero : H 0 = 0 := by unfold H; norm_num
lemma H_one : H 1 = 1 / 2 := by unfold H; norm_num

/-- Vertices with a value strictly between `0` and `1`. -/
def mid (φ : V → ℝ) [DecidablePred fun v => 0 < φ v ∧ φ v < 1] : Finset V :=
  univ.filter fun v => 0 < φ v ∧ φ v < 1

open Classical in
lemma not_mid {φ : V → ℝ} (hφ : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1) {v : V} (hv : v ∉ mid φ) :
    φ v = 0 ∨ φ v = 1 := by
  simp only [mid, mem_filter, mem_univ, true_and, not_and, not_lt] at hv
  rcases (hφ v).1.eq_or_lt with h | h
  · exact Or.inl h.symm
  · exact Or.inr (le_antisymm (hφ v).2 (hv h))

lemma sum_pairs_le (S : Finset V) {a : ℝ} (ha : 0 ≤ a) :
    ∑ u, ∑ v, (if u ∈ S ∧ v ∈ S then a else 0) = a * (S.card : ℝ) ^ 2 := by
  have : ∀ u v : V, (if u ∈ S ∧ v ∈ S then a else 0)
      = (if u ∈ S then 1 else 0) * (if v ∈ S then a else 0) := fun u v => by
    by_cases h1 : u ∈ S <;> by_cases h2 : v ∈ S <;> simp [h1, h2]
  simp_rw [this, ← mul_sum, ← sum_mul]
  simp; ring

open Classical in
/-- Light vertices, first bound: `E ≥ λ/2 - K²/4`. -/
lemma light_one {lam : ℕ} (hG : G.IsEdgeConnected lam) {φ : V → ℝ}
    (hφ : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1) {x y : V} (hx : φ x = 1) (hy : φ y = 0) :
    (lam : ℝ) / 2 - ((mid φ).card : ℝ) ^ 2 / 4 ≤ energy G φ := by
  have h1 := coarea hG (fun v => H (φ v)) x y
  simp only [hx, hy, H_zero, H_one] at h1
  have h2 : ∀ u v, (if G.Adj u v then |H (φ u) - H (φ v)| else 0)
      ≤ (if G.Adj u v then (φ u - φ v) ^ 2 else 0)
        + (if u ∈ mid φ ∧ v ∈ mid φ then (1 / 2 : ℝ) else 0) := by
    intro u v
    have key : |H (φ u) - H (φ v)| ≤ (φ u - φ v) ^ 2
        + (if u ∈ mid φ ∧ v ∈ mid φ then (1 / 2 : ℝ) else 0) := by
      have hu := H_mem (hφ u).1 (hφ u).2
      have hv := H_mem (hφ v).1 (hφ v).2
      by_cases h : u ∈ mid φ ∧ v ∈ mid φ
      · rw [if_pos h, abs_le]; constructor <;> nlinarith [sq_nonneg (φ u - φ v)]
      · rw [if_neg h, add_zero]
        rw [not_and_or] at h
        rcases h with h | h
        · rcases not_mid hφ h with h | h
          · rw [h, H_zero, zero_sub, abs_neg, abs_of_nonneg hv.1]
            have := H_le (t := φ v); linarith
          · rw [h, H_one, abs_of_nonneg (by linarith)]
            exact H_ge
        · rcases not_mid hφ h with h | h
          · rw [h, H_zero, sub_zero, abs_of_nonneg hu.1, sub_zero]
            exact H_le
          · rw [h, H_one, abs_sub_comm, abs_of_nonneg (by linarith)]
            have := H_ge (t := φ u); nlinarith
    have hnn : (0 : ℝ) ≤ if u ∈ mid φ ∧ v ∈ mid φ then (1 / 2 : ℝ) else 0 := by
      split_ifs <;> norm_num
    by_cases ha : G.Adj u v
    · simpa only [ha, if_true] using key
    · simpa only [ha, if_false, zero_add] using hnn
  have h3 : ∑ u, ∑ v, (if G.Adj u v then |H (φ u) - H (φ v)| else 0)
      ≤ ∑ u, ∑ v, ((if G.Adj u v then (φ u - φ v) ^ 2 else 0)
        + (if u ∈ mid φ ∧ v ∈ mid φ then (1 / 2 : ℝ) else 0)) :=
    sum_le_sum fun u _ => sum_le_sum fun v _ => h2 u v
  simp_rw [sum_add_distrib] at h3
  rw [sum_pairs_le _ (by norm_num)] at h3
  unfold energy; linarith

open Classical in
/-- Light vertices, second bound: with `l = λ - K²/2` and `s ≤ δ - K`, `E ≥ l (1 - l / s)`. -/
lemma light_two {lam δ : ℕ} (hG : G.IsEdgeConnected lam) (hδ : ∀ v, δ ≤ G.degree v) {φ : V → ℝ}
    (hφ : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1) {x y : V} (hx : φ x = 1) (hy : φ y = 0) {s l : ℝ} (hs : 0 < s)
    (hsδ : s ≤ δ - (mid φ).card) (hl : l = lam - ((mid φ).card : ℝ) ^ 2 / 2) (hl0 : 0 ≤ l)
    (hls : l ≤ s) :
    l * (1 - l / s) ≤ energy G φ := by
  set S := mid φ with hS
  set θ := 1 - l / s with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ, sub_nonneg, div_le_one hs]; exact hls
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith [div_nonneg hl0 hs.le]
  let g : V → ℝ := fun v => if φ v ≤ 1 / 2 then 0 else 1
  have hg : ∀ u v, |g u - g v| ≤ 1 := fun u v => by
    simp only [g]; split_ifs <;> norm_num
  have hco := coarea hG g x y
  have hgx : g x = 1 := by simp only [g, hx]; norm_num
  have hgy : g y = 0 := by simp only [g, hy]; norm_num
  rw [hgx, hgy, split_sum S _ fun u v => by simp only [G.adj_comm u v, abs_sub_comm (g u)]] at hco
  have hSS : ∑ u ∈ S, ∑ v ∈ S, (if G.Adj u v then |g u - g v| else 0) ≤ (S.card : ℝ) ^ 2 := by
    calc _ ≤ ∑ u ∈ S, ∑ v ∈ S, (1 : ℝ) := sum_le_sum fun u _ => sum_le_sum fun v _ => by
            split_ifs
            · exact hg u v
            · norm_num
      _ = _ := by simp; ring
  -- contribution of one light vertex
  let C : V → ℝ := fun u => ∑ v ∈ Sᶜ, if G.Adj u v then |g u - g v| else 0
  let W : V → ℝ := fun u => ∑ v ∈ Sᶜ, if G.Adj u v then (φ u - φ v) ^ 2 else 0
  have hW : ∀ u, 0 ≤ W u := fun u => sum_nonneg fun v _ => by split_ifs <;> positivity
  have hC : ∀ u, 0 ≤ C u := fun u => sum_nonneg fun v _ => by split_ifs <;> positivity
  have hone : ∀ u, min (C u) l * θ ≤ W u := by
    intro u
    let A : ℝ := ∑ v ∈ Sᶜ, if G.Adj u v ∧ φ v = 0 then 1 else 0
    let B : ℝ := ∑ v ∈ Sᶜ, if G.Adj u v ∧ φ v = 1 then 1 else 0
    have hA : 0 ≤ A := sum_nonneg fun v _ => by split_ifs <;> norm_num
    have hB : 0 ≤ B := sum_nonneg fun v _ => by split_ifs <;> norm_num
    have hAB : A + B = nb G u Sᶜ := by
      simp only [A, B, nb]; rw [← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      rcases not_mid hφ (mem_compl.1 hv) with h | h <;> by_cases ha : G.Adj u v <;> simp [h, ha]
    have hsAB : s ≤ A + B := by rw [hAB]; exact hsδ.trans (nb_compl_ge hδ u S)
    have hWu : W u = A * (φ u) ^ 2 + B * (1 - φ u) ^ 2 := by
      simp only [W, A, B]; rw [sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      rcases not_mid hφ (mem_compl.1 hv) with h | h <;> by_cases ha : G.Adj u v <;> simp [h, ha]
      ring
    by_cases hu : φ u ≤ 1 / 2
    · have hCu : C u = B := by
        simp only [C, B]
        refine sum_congr rfl fun v hv => ?_
        rcases not_mid hφ (mem_compl.1 hv) with h | h <;> by_cases ha : G.Adj u v <;>
          simp only [g, h, ha, hu] <;> norm_num
      rw [hCu, hWu]
      exact scalar (hφ u).1 hu hs hsAB hB hl0 hls
    · have hCu : C u = A := by
        simp only [C, A]
        refine sum_congr rfl fun v hv => ?_
        rcases not_mid hφ (mem_compl.1 hv) with h | h <;> by_cases ha : G.Adj u v <;>
          simp only [g, h, ha, hu] <;> norm_num
      rw [hCu, hWu]
      have := scalar (p := 1 - φ u) (a := B) (b := A) (s := s) (l := l) (by linarith [(hφ u).2])
        (by linarith) hs (by linarith) hA hl0 hls
      have e : 1 - (1 - φ u) = φ u := by ring
      rw [e] at this; linarith
  have hE := split_sum S (fun u v => if G.Adj u v then (φ u - φ v) ^ 2 else 0) fun u v => by
    simp only [G.adj_comm u v]; split_ifs <;> ring
  have hE1 : 0 ≤ ∑ u ∈ S, ∑ v ∈ S, (if G.Adj u v then (φ u - φ v) ^ 2 else 0) :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => by split_ifs <;> positivity
  have hZ : ∑ u ∈ Sᶜ, ∑ v ∈ Sᶜ, (if G.Adj u v then (φ u - φ v) ^ 2 else 0)
      = ∑ u ∈ Sᶜ, ∑ v ∈ Sᶜ, (if G.Adj u v then |g u - g v| else 0) := by
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    rcases not_mid hφ (mem_compl.1 hu) with h | h <;>
      rcases not_mid hφ (mem_compl.1 hv) with h' | h' <;> by_cases ha : G.Adj u v <;>
        simp only [g, h, h', ha] <;> norm_num
  set Z := ∑ u ∈ Sᶜ, ∑ v ∈ Sᶜ, (if G.Adj u v then |g u - g v| else 0) with hZdef
  have hZ0 : 0 ≤ Z := sum_nonneg fun u _ => sum_nonneg fun v _ => by split_ifs <;> positivity
  change _ = _ + 2 * ∑ u ∈ S, W u + _ at hE
  change _ ≤ _ + 2 * ∑ u ∈ S, C u + _ at hco
  rw [hZ] at hE
  have hEn : 2 * ∑ u ∈ S, W u + Z ≤ 2 * energy G φ := by unfold energy; linarith
  by_cases hbig : ∃ u ∈ S, l ≤ C u
  · obtain ⟨u, hu, hlu⟩ := hbig
    have h1 := hone u
    rw [min_eq_right hlu] at h1
    have h2 : W u ≤ ∑ u ∈ S, W u := single_le_sum (fun v _ => hW v) hu
    linarith
  · push Not at hbig
    have h1 : (∑ u ∈ S, C u) * θ ≤ ∑ u ∈ S, W u := by
      rw [sum_mul]
      refine sum_le_sum fun u hu => ?_
      have := hone u
      rwa [min_eq_left (hbig u hu).le] at this
    have h2 : Z * θ ≤ Z := mul_le_of_le_one_right hZ0 hθ1
    have h3 : 2 * l ≤ 2 * ∑ u ∈ S, C u + Z := by rw [hl]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 hθ0
    linarith

/-! ### Stretches with few vertices -/

/-- `P λ δ = λ max(1/2, 1 - λ/δ)`, the smallest energy between two clusters. -/
noncomputable def P (lam δ : ℝ) : ℝ := lam * max (1 / 2) (1 - lam / δ)

/-- Clipping to `[a, b]` and rescaling to `[0, 1]`. -/
noncomputable def clip (a b t : ℝ) : ℝ := (max a (min b t) - a) / (b - a)

lemma clip_mem {a b : ℝ} (hab : a < b) (t : ℝ) : 0 ≤ clip a b t ∧ clip a b t ≤ 1 := by
  have h : 0 < b - a := sub_pos.2 hab
  unfold clip
  refine ⟨div_nonneg (sub_nonneg.2 (le_max_left _ _)) h.le, (div_le_one h).2 ?_⟩
  exact sub_le_sub_right (max_le hab.le (min_le_left _ _)) _

lemma clip_top {a b t : ℝ} (hab : a < b) (h : b ≤ t) : clip a b t = 1 := by
  unfold clip; rw [min_eq_left h, max_eq_right hab.le, div_self (sub_pos.2 hab).ne']

lemma clip_bot {a b t : ℝ} (h : t ≤ a) : clip a b t = 0 := by
  unfold clip; rw [max_eq_left ((min_le_right _ _).trans h), sub_self, zero_div]

lemma clip_inner {a b t : ℝ} (hab : a < b) (h0 : 0 < clip a b t) (h1 : clip a b t < 1) :
    a < t ∧ t < b := by
  constructor
  · by_contra h; rw [clip_bot (not_lt.1 h)] at h0; exact lt_irrefl _ h0
  · by_contra h; rw [clip_top hab (not_lt.1 h)] at h1; exact lt_irrefl _ h1

/-- `(b - a) (clip t - clip t')` has the sign of `t - t'` and at most its absolute value. -/
lemma clip_sub {a b : ℝ} (hab : a < b) (t t' : ℝ) :
    ((b - a) * (clip a b t - clip a b t')) ^ 2
      ≤ ((b - a) * (clip a b t - clip a b t')) * (t - t') := by
  have h : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have e : (b - a) * (clip a b t - clip a b t') = max a (min b t) - max a (min b t') := by
    unfold clip; field_simp; ring
  rw [e]
  rcases le_total t' t with h1 | h1
  · have m1 : max a (min b t') ≤ max a (min b t) := max_le_max le_rfl (min_le_min le_rfl h1)
    have m2 : max a (min b t) - max a (min b t') ≤ t - t' := by
      rcases le_total b t with c1 | c1 <;> rcases le_total b t' with c2 | c2 <;>
        simp only [c1, c2, min_eq_left, min_eq_right] <;>
        rcases le_total a t with c3 | c3 <;> rcases le_total a t' with c4 | c4 <;>
        simp only [c3, c4, hab.le, max_eq_left, max_eq_right] <;> linarith
    nlinarith
  · have m1 : max a (min b t) ≤ max a (min b t') := max_le_max le_rfl (min_le_min le_rfl h1)
    have m2 : max a (min b t') - max a (min b t) ≤ t' - t := by
      rcases le_total b t with c1 | c1 <;> rcases le_total b t' with c2 | c2 <;>
        simp only [c1, c2, min_eq_left, min_eq_right] <;>
        rcases le_total a t with c3 | c3 <;> rcases le_total a t' with c4 | c4 <;>
        simp only [c3, c4, hab.le, max_eq_left, max_eq_right] <;> linarith
    nlinarith

lemma energy_clip_le {a b : ℝ} (hab : a < b) (f : V → ℝ) :
    (b - a) ^ 2 * energy G (fun v => clip a b (f v)) ≤ energy G f := by
  unfold energy
  rw [← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  split_ifs
  · have := clip_sub hab (f u) (f v)
    nlinarith [sq_nonneg ((b - a) * (clip a b (f u) - clip a b (f v)) - (f u - f v))]
  · simp

lemma P_le {lam δ : ℝ} (h1 : 0 < lam) (h2 : lam ≤ δ) : P lam δ ≤ lam ∧ P lam δ ≤ δ / 2 := by
  have hδ : 0 < δ := h1.trans_le h2
  have ht : 0 < lam / δ := div_pos h1 hδ
  unfold P
  rcases le_total (1 / 2) (1 - lam / δ) with h | h
  · rw [max_eq_right h]
    have e : lam = lam / δ * δ := by field_simp
    refine ⟨by nlinarith, ?_⟩
    have : lam * (1 - lam / δ) = δ * (lam / δ * (1 - lam / δ)) := by field_simp
    rw [this]; nlinarith [sq_nonneg (lam / δ - 1 / 2)]
  · rw [max_eq_left h]; constructor <;> linarith

lemma P_nonneg {lam δ : ℝ} (h1 : 0 ≤ lam) : 0 ≤ P lam δ :=
  mul_nonneg h1 (le_trans (by norm_num) (le_max_left _ _))

/-- The arithmetic that combines the two bounds for light vertices. -/
lemma arith {lam δ M E : ℝ} {K : ℕ} (hM : 1 ≤ M) (hMδ : 4 * M ^ 2 ≤ δ) (h1 : 1 ≤ lam)
    (h2 : lam ≤ δ) (hK : K * δ ≤ M * lam) (hE1 : lam / 2 - (K : ℝ) ^ 2 / 4 ≤ E)
    (hE2 : ∀ s l : ℝ, 0 < s → s ≤ δ - K → l = lam - (K : ℝ) ^ 2 / 2 → 0 ≤ l → l ≤ s →
      l * (1 - l / s) ≤ E) :
    (1 - 4 * M ^ 2 / δ) * P lam δ ≤ E := by
  have hδ : 0 < δ := by linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hKK : (K : ℝ) ≤ (K : ℝ) ^ 2 := by
    have : K ≤ K ^ 2 := Nat.le_self_pow (by norm_num) K
    exact_mod_cast this
  obtain ⟨e, he⟩ : ∃ e, e = M ^ 2 / δ := ⟨_, rfl⟩
  have heδ : e * δ = M ^ 2 := by rw [he]; field_simp
  have he0 : 0 ≤ e := by rw [he]; positivity
  have he1 : e ≤ 1 / 4 := by rw [he, div_le_iff₀ hδ]; linarith
  have hK2 : (K : ℝ) ^ 2 ≤ e * lam := by
    have a1 : (K * δ) ^ 2 ≤ (M * lam) ^ 2 := pow_le_pow_left₀ (by positivity) hK 2
    have a2 : (M * lam) ^ 2 ≤ M ^ 2 * lam * δ := by
      have : 0 ≤ M ^ 2 * lam * (δ - lam) := by
        have := sub_nonneg.2 h2; positivity
      nlinarith
    have a3 : (K : ℝ) ^ 2 * δ ^ 2 ≤ e * lam * δ ^ 2 := by
      calc (K : ℝ) ^ 2 * δ ^ 2 = (K * δ) ^ 2 := by ring
        _ ≤ M ^ 2 * lam * δ := a1.trans a2
        _ = e * lam * δ ^ 2 := by rw [← heδ]; ring
    exact le_of_mul_le_mul_right a3 (by positivity)
  have hKM : (K : ℝ) ≤ M := by
    have : (K : ℝ) * δ ≤ M * δ := hK.trans (by gcongr)
    exact le_of_mul_le_mul_right this hδ
  have h4 : 4 * M ^ 2 / δ = 4 * e := by rw [he]; ring
  rw [h4]
  obtain ⟨t, ht⟩ : ∃ t, t = lam / δ := ⟨_, rfl⟩
  have htδ : t * δ = lam := by rw [ht]; field_simp
  have ht0 : 0 < t := by rw [ht]; positivity
  unfold P
  rw [← ht]
  rcases le_total (1 / 2) (1 - t) with h | h
  · rw [max_eq_right h]
    have hel : e * lam ≤ lam / 4 := by nlinarith
    have hl2 : lam ≤ δ / 2 := by nlinarith
    have hs : 0 < δ - K := by linarith
    have hl0 : 0 ≤ lam - (K : ℝ) ^ 2 / 2 := by linarith
    refine le_trans ?_ (hE2 (δ - K) (lam - (K : ℝ) ^ 2 / 2) hs le_rfl rfl hl0 (by linarith))
    have b1 : lam / (δ - K) ≤ t + e := by
      rw [div_le_iff₀ hs]
      have : (t + e) * K ≤ M ^ 2 := by nlinarith
      nlinarith
    have b2 : (lam - (K : ℝ) ^ 2 / 2) / (δ - K) ≤ t + e :=
      le_trans (div_le_div_of_nonneg_right (by nlinarith) hs.le) b1
    have b3 : lam * (1 - e / 2) ≤ lam - (K : ℝ) ^ 2 / 2 := by linarith
    calc (1 - 4 * e) * (lam * (1 - t)) = lam * ((1 - 4 * e) * (1 - t)) := by ring
      _ ≤ lam * ((1 - e / 2) * (1 - (t + e))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          nlinarith [mul_nonneg he0 (by linarith : (0 : ℝ) ≤ 1 - t - 1 / 2), mul_nonneg he0 he0]
      _ = lam * (1 - e / 2) * (1 - (t + e)) := by ring
      _ ≤ _ := mul_le_mul b3 (by linarith) (by linarith) hl0
  · rw [max_eq_left h]
    nlinarith

lemma factor_mem {η e : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) (he : 0 ≤ e) (he1 : e ≤ 1) :
    0 ≤ (1 - 2 * η) ^ 2 * (1 - e) ∧ (1 - 2 * η) ^ 2 * (1 - e) ≤ 1 := by
  have h1 : (1 - 2 * η) ^ 2 ≤ 1 := by nlinarith
  exact ⟨mul_nonneg (sq_nonneg _) (by linarith), mul_le_one₀ h1 (by linarith) (by linarith)⟩

open Classical in
/-- **Stretch lemma.** If at most `(1 - ε) δ` vertices have a value strictly between `0` and `1`,
then the energy is at least `P λ δ`, up to a factor close to one. -/
lemma window {lam δ : ℕ} (hG : G.IsEdgeConnected lam) (hδ : ∀ v, δ ≤ G.degree v) (h1 : 1 ≤ lam)
    (h2 : lam ≤ δ) {ε η M : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη2 : η < 1 / 2)
    (hM : M * (ε * η ^ 2) = 1) (hM1 : 1 ≤ M) (hMδ : 4 * M ^ 2 ≤ δ) {φ : V → ℝ}
    (hφ : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1) {x y : V} (hx : φ x = 1) (hy : φ y = 0)
    (hS : ((mid φ).card : ℝ) ≤ (1 - ε) * δ) :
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
  let ψ : V → ℝ := fun v => clip η (1 - η) (φ v)
  have hin : ∀ u ∈ mid ψ, η < φ u ∧ φ u < 1 - η := fun u hu =>
    clip_inner hab (mem_filter.1 hu).2.1 (mem_filter.1 hu).2.2
  have hsub : mid ψ ⊆ mid φ := fun u hu => by
    have := hin u hu
    exact mem_filter.2 ⟨mem_univ _, by linarith, by linarith⟩
  have hcard := energy_ge_card (G := G) φ (mid ψ) (mid φ)ᶜ
    (disjoint_left.2 fun u hu h => (mem_compl.1 h) (hsub hu)) (t := ε * δ) hη.le
    (fun u _ => le_trans (by linarith) (nb_compl_ge hδ u (mid φ)))
    (fun u hu v hv => by
      have h3 := hin u hu
      rcases not_mid hφ (mem_compl.1 hv) with h | h
      · rw [h, sub_zero, abs_of_pos (by linarith)]; exact h3.1.le
      · rw [h, abs_sub_comm, abs_of_pos (by linarith)]; linarith)
  have hK : ((mid ψ).card : ℝ) * δ ≤ M * lam := by
    have a1 : ((mid ψ).card : ℝ) * (ε * δ * η ^ 2) ≤ lam := by linarith [hP.1]
    have a2 := mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ M)
    calc ((mid ψ).card : ℝ) * δ = (mid ψ).card * δ * (M * (ε * η ^ 2)) := by rw [hM, mul_one]
      _ = M * ((mid ψ).card * (ε * δ * η ^ 2)) := by ring
      _ ≤ _ := a2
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
/-- **End lemma.** The first `(1 - ε) δ` vertices are close to the minimum. -/
lemma window_end {δ : ℕ} (hδ : ∀ v, δ ≤ G.degree v) {ε η M : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hη2 : η < 1 / 2) (hM : M * (ε * η ^ 2) = 1) (hM1 : 1 ≤ M) (hMδ : 4 * M ^ 2 ≤ δ) {φ : V → ℝ}
    (hφ : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1) {y : V} (hy : φ y = 0)
    (hS : ((univ.filter fun v => φ v < 1).card : ℝ) ≤ (1 - ε) * δ) :
    (δ - M) * (1 - η) ^ 2 ≤ energy G φ := by
  have hMd : M ≤ δ := by nlinarith
  rcases le_or_gt (δ : ℝ) (energy G φ) with hE | hE
  · refine le_trans ?_ hE
    have : (1 - η) ^ 2 ≤ 1 := by nlinarith
    calc (δ - M) * (1 - η) ^ 2 ≤ (δ - M) * 1 := by gcongr
      _ ≤ _ := by linarith
  set A := univ.filter fun v => φ v < 1 - η with hA
  have h1 := energy_ge_card (G := G) φ A (univ.filter fun v => φ v < 1)ᶜ
    (disjoint_left.2 fun u hu h => (mem_compl.1 h) (mem_filter.2 ⟨mem_univ _, by
      have := (mem_filter.1 hu).2; linarith⟩)) (t := ε * δ) hη.le
    (fun u _ => le_trans (by linarith) (nb_compl_ge hδ u _))
    (fun u hu v hv => by
      have h3 := (mem_filter.1 hu).2
      have h4 : 1 ≤ φ v := by
        by_contra h; exact (mem_compl.1 hv) (mem_filter.2 ⟨mem_univ _, not_le.1 h⟩)
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith)
  have hδ0 : (0 : ℝ) < δ := by linarith
  have hAM : (A.card : ℝ) ≤ M := by
    have a1 : (A.card : ℝ) * (ε * δ * η ^ 2) ≤ δ := by linarith
    have a2 := mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ M)
    have a3 : (A.card : ℝ) * δ ≤ M * δ := by
      calc (A.card : ℝ) * δ = A.card * δ * (M * (ε * η ^ 2)) := by rw [hM, mul_one]
        _ = M * (A.card * (ε * δ * η ^ 2)) := by ring
        _ ≤ _ := a2
    exact le_of_mul_le_mul_right a3 hδ0
  have h2 := energy_ge_card (G := G) φ {y} Aᶜ
    (by
      rw [disjoint_singleton_left, mem_compl, not_not]
      exact mem_filter.2 ⟨mem_univ _, by rw [hy]; linarith⟩) (t := δ - M) (η := 1 - η)
    (by linarith)
    (fun u _ => le_trans (by linarith) (nb_compl_ge hδ u A))
    (fun u hu v hv => by
      rw [mem_singleton.1 hu, hy, zero_sub, abs_neg, abs_of_nonneg (hφ v).1]
      by_contra h; exact (mem_compl.1 hv) (mem_filter.2 ⟨mem_univ _, not_le.1 h⟩))
  simpa using h2

/-! ### Currents -/

lemma sum_mul_lap (f g : V → ℝ) :
    ∑ u, g u * (G.lapMatrix ℝ *ᵥ f) u
      = (∑ u, ∑ v, if G.Adj u v then (g u - g v) * (f u - f v) else 0) / 2 := by
  have h0 : ∀ u, (G.lapMatrix ℝ *ᵥ f) u = ∑ v, if G.Adj u v then f u - f v else 0 := by
    intro u
    rw [lapMatrix_mulVec_apply, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
      ← sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have h1 : ∑ u, g u * (G.lapMatrix ℝ *ᵥ f) u
      = ∑ u, ∑ v, if G.Adj u v then g u * (f u - f v) else 0 := by
    refine sum_congr rfl fun u _ => ?_
    rw [h0, mul_sum]
    exact sum_congr rfl fun v _ => by split_ifs <;> simp
  have h2 : ∑ u, ∑ v, (if G.Adj u v then g u * (f u - f v) else 0)
      = ∑ u, ∑ v, if G.Adj u v then g v * (f v - f u) else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp only [G.adj_comm]
  have h3 : ∑ u, ∑ v, (if G.Adj u v then (g u - g v) * (f u - f v) else 0)
      = ∑ u, ∑ v, (if G.Adj u v then g u * (f u - f v) else 0)
        + ∑ u, ∑ v, if G.Adj u v then g v * (f v - f u) else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by split_ifs <;> ring
  rw [h3, ← h2, h1]; ring

/-- For a unit current the energy in a stretch of the potential is at most its length. -/
lemma current_clip {x y : V} {f : V → ℝ} (hf : IsUnitPotential G x y f) {a b : ℝ} (hab : a < b) :
    (b - a) * energy G (fun v => clip a b (f v)) ≤ 1 := by
  have hba : 0 < b - a := sub_pos.2 hab
  let g : V → ℝ := fun v => (b - a) * clip a b (f v)
  have h1 := sum_mul_lap (G := G) f g
  have h2 : ∑ u, g u * (G.lapMatrix ℝ *ᵥ f) u = g x - g y := by
    rw [hf]
    have := dotProduct_sub g (Pi.single x 1) (Pi.single y 1)
    simp only [dotProduct_single, mul_one] at this
    exact this
  have h3 : (b - a) ^ 2 * energy G (fun v => clip a b (f v))
      ≤ (∑ u, ∑ v, if G.Adj u v then (g u - g v) * (f u - f v) else 0) / 2 := by
    unfold energy
    rw [← mul_div_assoc, mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (by norm_num)
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    split_ifs
    · have := clip_sub hab (f u) (f v)
      simp only [g]; nlinarith
    · simp
  have h4 : g x - g y ≤ b - a := by
    have hx := (clip_mem hab (f x)).2
    have hy := (clip_mem hab (f y)).1
    simp only [g]; nlinarith
  rw [← h1, h2] at h3
  refine le_of_mul_le_mul_left ?_ hba
  nlinarith

/-! ### The theorem -/

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Explicit form.** With `M = 1 / (ε η²)` and `4 M² ≤ δ`:
`R (1 - ε) (1 - 2η)² (1 - 4 M² / δ) δ P(λ, δ) ≤ h`. -/
theorem resistance_mul_le_explicit {lam δ : ℕ} (hG : G.IsEdgeConnected lam)
    (hδ : ∀ v, δ ≤ G.degree v) (h1 : 1 ≤ lam) (h2 : lam ≤ δ) {ε η M : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hη : 0 < η) (hη2 : η < 1 / 2) (hM : M * (ε * η ^ 2) = 1) (hMδ : 4 * M ^ 2 ≤ δ)
    {x y : V} {f : V → ℝ} (hf : IsUnitPotential G x y f) :
    (f x - f y) * ((1 - ε) * δ * ((1 - 2 * η) ^ 2 * (1 - 4 * M ^ 2 / δ) * P lam δ))
      ≤ Fintype.card V := by
  have h1' : (1 : ℝ) ≤ lam := by exact_mod_cast h1
  have h2' : (lam : ℝ) ≤ δ := by exact_mod_cast h2
  have hδ0 : (0 : ℝ) < δ := by linarith
  have hM1 : 1 ≤ M := by
    have a1 : ε * η ^ 2 ≤ 1 := by nlinarith [sq_nonneg η, mul_pos hε (sq_pos_of_pos hη)]
    have a2 : 0 < ε * η ^ 2 := by positivity
    by_contra h; push Not at h; nlinarith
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
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌊(1 - ε) * δ⌋₊ := ⟨_, rfl⟩
  have hrle : (r : ℝ) ≤ (1 - ε) * δ := by
    rw [hr]; exact Nat.floor_le (mul_nonneg (by linarith) hδ0.le)
  have hrlt : (1 - ε) * δ < r + 1 := by rw [hr]; exact Nat.lt_floor_add_one _
  have hrδ : r ≤ δ := by
    have : (r : ℝ) ≤ δ := hrle.trans (by nlinarith)
    exact_mod_cast this
  have hcardδ : δ + 1 ≤ Fintype.card V := (hδ x).trans_lt (G.degree_lt_card_verts x)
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
    have h5 := window hG hδ h1 h2 hε hη hη2 hM hM1 hMδ (φ := fun v => clip (X i) (X j) (f v))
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
    have h5 := window_end hδ hε hη hη2 hM hM1 hMδ (φ := fun v => clip (X 0) (X r) (f v))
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
    have h5 := window_end hδ hε hη hη2 hM hM1 hMδ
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
      (mul_nonneg (mul_nonneg (by linarith) hδ0.le) hW0)).trans (Nat.cast_nonneg _)
  · have a0 : 0 ≤ (f x - f y) * W := mul_nonneg hpos.le hW0
    calc (f x - f y) * ((1 - ε) * δ * W) = ((f x - f y) * W) * ((1 - ε) * δ) := by ring
      _ ≤ ((f x - f y) * W) * (r + 1) := mul_le_mul_of_nonneg_left hrlt.le a0
      _ ≤ (n + 1) * (r + 1) := mul_le_mul_of_nonneg_right hR (by positivity)
      _ ≤ _ := hcount

lemma one_div_P {lam δ : ℝ} (h1 : 0 < lam) (h2 : lam ≤ δ) :
    1 / P lam δ = 1 / lam + 1 / max lam (δ - lam) := by
  have hδ : 0 < δ := h1.trans_le h2
  unfold P
  rcases le_total lam (δ - lam) with h | h
  · have h3 : 1 / 2 ≤ 1 - lam / δ := by
      have : lam / δ ≤ 1 / 2 := by rw [div_le_iff₀ hδ]; linarith
      linarith
    have h4 : δ - lam ≠ 0 := by linarith
    rw [max_eq_right h, max_eq_right h3]
    have h5 : 1 - lam / δ = (δ - lam) / δ := by field_simp
    rw [h5]; field_simp; ring
  · have h3 : 1 - lam / δ ≤ 1 / 2 := by
      have : 1 / 2 ≤ lam / δ := by rw [le_div_iff₀ hδ]; linarith
      linarith
    rw [max_eq_left h, max_eq_left h3]
    field_simp; ring

universe u

open Classical in
/-- **Upper bound of Theorem 1 of the note.** For every `ε > 0` there is `D` such that for all
`δ ≥ D` and `1 ≤ λ ≤ δ`, in every simple graph with minimum degree at least `δ` and edge-connectivity
at least `λ`, every effective resistance is at most
`(1 + ε) (h / δ) (1 / λ + 1 / max λ (δ - λ))`, where `h` is the number of vertices. -/
theorem effectiveResistance_le_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ δ lam : ℕ, D ≤ δ → 1 ≤ lam → lam ≤ δ →
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.IsEdgeConnected lam →
        (∀ v, δ ≤ G.degree v) → ∀ x y : V,
          effectiveResistance G x y
            ≤ (1 + ε) * (Fintype.card V / δ) * (1 / lam + 1 / max (lam : ℝ) (δ - lam)) := by
  obtain ⟨t, ht⟩ : ∃ t, t = ε / (6 * (1 + ε)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht6 : (1 - 6 * t) * (1 + ε) = 1 := by rw [ht]; field_simp; ring
  have ht1 : t < 1 / 6 := by nlinarith
  let M : ℝ := 1 / (t * t ^ 2)
  have hM : M * (t * t ^ 2) = 1 := by simp only [M]; field_simp
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * M ^ 2 / t)
  refine ⟨D, fun δ lam hδD h1 h2 V _ G hG hδ x y => ?_⟩
  have hδ1 : 4 * M ^ 2 / t ≤ δ := hD.trans (by exact_mod_cast hδD)
  have h1' : (1 : ℝ) ≤ lam := by exact_mod_cast h1
  have h2' : (lam : ℝ) ≤ δ := by exact_mod_cast h2
  have hδ0 : (0 : ℝ) < δ := by linarith
  have hsmall : 4 * M ^ 2 / δ ≤ t := by
    rw [div_le_iff₀ ht0] at hδ1; rw [div_le_iff₀ hδ0]; linarith
  have hMδ : 4 * M ^ 2 ≤ δ := by
    rw [div_le_iff₀ hδ0] at hsmall; nlinarith
  have : Nonempty V := ⟨x⟩
  have hconn := hG.connected (by omega)
  obtain ⟨f, hf⟩ := exists_isUnitPotential hconn x y
  rw [effectiveResistance_eq hconn hf]
  have key := resistance_mul_le_explicit hG hδ h1 h2 ht0 (by linarith) ht0 (by linarith) hM hMδ hf
  have hPpos : 0 < P lam δ := by
    unfold P; exact mul_pos (by linarith) (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hcard : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hbound : (1 - 6 * t) ≤ (1 - t) * ((1 - 2 * t) ^ 2 * (1 - 4 * M ^ 2 / δ)) := by
    have a1 : 1 - 4 * t ≤ (1 - 2 * t) ^ 2 := by nlinarith
    have a2 : (1 - 4 * t) * (1 - t) ≤ (1 - 2 * t) ^ 2 * (1 - 4 * M ^ 2 / δ) :=
      mul_le_mul a1 (by linarith) (by linarith) (sq_nonneg _)
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 1 - t)
    refine le_trans ?_ a3
    nlinarith [mul_pos ht0 ht0, mul_pos (mul_pos ht0 ht0) ht0]
  rcases le_or_gt (f x - f y) 0 with hneg | hpos
  · refine hneg.trans ?_
    rw [← one_div_P (by linarith) h2']; positivity
  rw [← one_div_P (by linarith) h2']
  have e1 : (1 + ε) * ((Fintype.card V : ℝ) / δ) * (1 / P lam δ)
      = ((1 + ε) * Fintype.card V) / (δ * P lam δ) := by field_simp
  rw [e1, le_div_iff₀ (by positivity)]
  have hQ : 0 ≤ (f x - f y) * (δ * P lam δ) := by positivity
  have a4 : (f x - f y) * (δ * P lam δ) * (1 - 6 * t) ≤ Fintype.card V := by
    refine le_trans (mul_le_mul_of_nonneg_left hbound hQ) (le_trans (le_of_eq ?_) key)
    ring
  calc (f x - f y) * (δ * P lam δ)
      = ((f x - f y) * (δ * P lam δ) * (1 - 6 * t)) * (1 + ε) := by
        rw [mul_assoc, ht6, mul_one]
    _ ≤ Fintype.card V * (1 + ε) := by gcongr
    _ = _ := by ring

open Classical in
/-- **Corollary 3 of the note, upper bound.** For every `ε > 0` there is `D` such that for all `λ ≥ D`,
in every simple `λ`-edge-connected graph with `h` vertices every effective resistance is at most
`(1 + ε) * 2 h / λ ^ 2`. -/
theorem effectiveResistance_le_two_div_sq (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ lam : ℕ, D ≤ lam → 1 ≤ lam →
      ∀ (V : Type u) [Fintype V] [Nontrivial V] (G : SimpleGraph V), G.IsEdgeConnected lam →
        ∀ x y : V, effectiveResistance G x y ≤ (1 + ε) * (2 * Fintype.card V / (lam : ℝ) ^ 2) := by
  obtain ⟨D, hD⟩ := effectiveResistance_le_asymptotic.{u} ε hε
  refine ⟨D, fun lam h h1 V _ _ G hG x y => ?_⟩
  have h2 := hD lam lam h h1 le_rfl V G hG (fun v => hG.le_degree) x y
  have h3 : (0 : ℝ) < lam := by exact_mod_cast h1
  rw [sub_self, max_eq_left h3.le] at h2
  refine h2.trans (le_of_eq ?_)
  field_simp; ring

end DegreeBound

#print axioms DegreeBound.resistance_mul_le_explicit
#print axioms DegreeBound.effectiveResistance_le_asymptotic
#print axioms DegreeBound.effectiveResistance_le_two_div_sq
