import EigenvalueSums

open Finset Matrix

noncomputable section

/-!
# Changing signs on one side of a cut

* `block_pair`: if the two diagonal blocks of `M` are at least `ℓ 0` and `ℓ 1`, and the `k`-th smallest
  eigenvalue is smaller than both, then its sum with the `k`-th largest one is at least `ℓ 0 + ℓ 1`.
* `lap_pair_low`, `lap_pair_odd`: `μ_k + μ_{n+1-k} ≥ δ + 1` if `μ_{n+1-k} < ⌊(δ + 1) / 2⌋`, and for
  every `k` if the minimum degree `δ` is odd.
* `adj_pair_odd`: `|λ_k + λ_{n+1-k}| ≤ Δ - 1` for every `k` if the maximum degree `Δ` is odd.
* `walk_pair_odd`: `θ_k + θ_{n+1-k} ≤ 1 - 1 / Δ` for every `k` if all degrees are odd.
* `lap_ge_succ`: `μ_k ≥ λ_k + 1` for every `k` if all degrees are odd.

The proof and the code were written with Claude (Anthropic).
-/

namespace EigenvaluePairs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- the part of `x` on side `j` -/
def side (p : V → Fin 2) (j : Fin 2) (x : V → ℝ) : V → ℝ := fun v => if p v = j then x v else 0

lemma side_mem (p : V → Fin 2) (j : Fin 2) (x : V → ℝ) : side p j x ∈ Wj p j :=
  fun v hv => by simp [side, hv]

omit [Fintype V] [DecidableEq V] in
lemma side_add (p : V → Fin 2) (x : V → ℝ) : x = side p 0 x + side p 1 x := by
  funext v
  have : p v = 0 ∨ p v = 1 := by omega
  rcases this with h | h <;> simp [side, h]

omit [DecidableEq V] in
lemma side_dot (p : V → Fin 2) (x : V → ℝ) :
    x ⬝ᵥ x = side p 0 x ⬝ᵥ side p 0 x + side p 1 x ⬝ᵥ side p 1 x := by
  simp only [dotProduct, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have : p v = 0 ∨ p v = 1 := by omega
  rcases this with h | h <;> simp [side, h]

/-- `x₀` times side 0 minus `x₁` times side 1 -/
def flip (p : V → Fin 2) (x₀ x₁ : ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun u := x₀ • side p 0 u - x₁ • side p 1 u
  map_add' u w := by
    funext v; simp only [side, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  map_smul' c u := by
    funext v
    simp only [side, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

lemma flip_apply (p : V → Fin 2) (x₀ x₁ : ℝ) (u : V → ℝ) :
    flip p x₀ x₁ u = x₀ • side p 0 u - x₁ • side p 1 u := rfl

lemma flip_inj (p : V → Fin 2) {x₀ x₁ : ℝ} (h0 : x₀ ≠ 0) (h1 : x₁ ≠ 0) :
    Function.Injective (flip p x₀ x₁) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  funext v
  have h := congrFun hu v
  rw [flip_apply] at h
  have : p v = 0 ∨ p v = 1 := by omega
  rcases this with hv | hv <;> simp [side, hv, h0, h1] at h <;> simpa using h

lemma flip_dot (p : V → Fin 2) (x₀ x₁ : ℝ) (u : V → ℝ) : flip p x₀ x₁ u ⬝ᵥ flip p x₀ x₁ u
    = x₀ ^ 2 * (side p 0 u ⬝ᵥ side p 0 u) + x₁ ^ 2 * (side p 1 u ⬝ᵥ side p 1 u) := by
  simp only [dotProduct, mul_sum, ← sum_add_distrib, flip_apply]
  refine sum_congr rfl fun v _ => ?_
  have : p v = 0 ∨ p v = 1 := by omega
  rcases this with h | h <;> simp [side, h] <;> ring

/-- the form after the change of signs -/
lemma flip_form {M : Matrix V V ℝ} (hM : M.IsHermitian) (p : V → Fin 2) (x₀ x₁ : ℝ) (u : V → ℝ) :
    flip p x₀ x₁ u ⬝ᵥ M *ᵥ flip p x₀ x₁ u + x₀ * x₁ * (u ⬝ᵥ M *ᵥ u)
      = x₀ * (x₀ + x₁) * (side p 0 u ⬝ᵥ M *ᵥ side p 0 u)
        + x₁ * (x₀ + x₁) * (side p 1 u ⬝ᵥ M *ᵥ side p 1 u) := by
  set a := side p 0 u with ha
  set b := side p 1 u with hb
  have hs : Mᵀ = M := by ext i j; simpa using hM.apply i j
  have sy : b ⬝ᵥ M *ᵥ a = a ⬝ᵥ M *ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  have hu : u ⬝ᵥ M *ᵥ u = a ⬝ᵥ M *ᵥ a + 2 * (a ⬝ᵥ M *ᵥ b) + b ⬝ᵥ M *ᵥ b := by
    conv_lhs => rw [side_add p u, ← ha, ← hb]
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, sy]; ring
  rw [hu, flip_apply, ← ha, ← hb]
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [sy]; ring

/-- lower bound for the form on a block -/
lemma block_ge {M : Matrix V V ℝ} (hM : M.IsHermitian) {s : V → ℝ} (hs : ∀ v, 0 < s v)
    {p : V → Fin 2} {j : Fin 2} {c : ℝ}
    (h : ∀ v, p v = j → pw (wt M s) p j v ≤ (M v v - c) * s v ^ 2) {x : V → ℝ} (hx : x ∈ Wj p j) :
    c * (x ⬝ᵥ x) ≤ x ⬝ᵥ M *ᵥ x := by
  have hN : (-M).IsHermitian := hM.neg
  have hw : wt (-M) s = wt M s := by funext u v; simp [wt]
  have := block_quad (c := -c) hN hs (fun v hv => by
    rw [hw, neg_apply]; have := h v hv; linarith) hx
  rw [neg_mulVec, dotProduct_neg] at this
  linarith

variable {M : Matrix V V ℝ} (hM : M.IsHermitian) {s : V → ℝ}

include hM in
/-- **The block lemma.** -/
theorem block_pair (hs : ∀ v, 0 < s v) (p : V → Fin 2) (ℓ : Fin 2 → ℝ)
    (h : ∀ v, pw (wt M s) p (p v) v ≤ (M v v - ℓ (p v)) * s v ^ 2) (k : Fin (Fintype.card V))
    (h0 : hM.eigenvalues₀ k.rev < ℓ 0) (h1 : hM.eigenvalues₀ k.rev < ℓ 1) :
    ℓ 0 + ℓ 1 ≤ hM.eigenvalues₀ k + hM.eigenvalues₀ k.rev := by
  set ε := hM.eigenvalues₀ k.rev with hε
  obtain ⟨U, hU, hUq⟩ := exists_low hM k.rev
  have y0 : 0 < ℓ 0 - ε := by linarith
  have y1 : 0 < ℓ 1 - ε := by linarith
  have inj := flip_inj p y0.ne' y1.ne'
  have hk := k.2
  have := le_eigenvalue hM k (U.map (flip p (ℓ 0 - ε) (ℓ 1 - ε))) (ℓ 0 + ℓ 1 - ε) (by
      rw [← (Submodule.equivMapOfInjective _ inj U).finrank_eq, hU, Fin.val_rev]; omega) (by
    rintro _ ⟨u, hu, rfl⟩
    have e := flip_form hM p (ℓ 0 - ε) (ℓ 1 - ε) u
    have b0 := block_ge (c := ℓ 0) hM hs (fun v hv => by have := h v; rwa [hv] at this)
      (side_mem p 0 u)
    have b1 := block_ge (c := ℓ 1) hM hs (fun v hv => by have := h v; rwa [hv] at this)
      (side_mem p 1 u)
    have q := hUq u hu
    rw [side_dot p u] at q
    rw [flip_dot]
    have c0 := mul_le_mul_of_nonneg_left b0
      (mul_pos y0 (by linarith : 0 < (ℓ 0 - ε) + (ℓ 1 - ε))).le
    have c1 := mul_le_mul_of_nonneg_left b1
      (mul_pos y1 (by linarith : 0 < (ℓ 0 - ε) + (ℓ 1 - ε))).le
    have c2 := mul_le_mul_of_nonneg_left q (mul_pos y0 y1).le
    rw [← hε] at c2
    linarith)
  linarith

include hM in
/-- the block lemma for two equal bounds: no condition on the eigenvalue -/
theorem block_pair_eq (hs : ∀ v, 0 < s v) (p : V → Fin 2) (ℓ : ℝ)
    (h : ∀ v, pw (wt M s) p (p v) v ≤ (M v v - ℓ) * s v ^ 2) (k : Fin (Fintype.card V)) :
    2 * ℓ ≤ hM.eigenvalues₀ k + hM.eigenvalues₀ k.rev := by
  by_cases h0 : hM.eigenvalues₀ k.rev < ℓ
  · have := block_pair hM hs p (fun _ => ℓ) h k h0 h0; linarith
  · by_cases h1 : hM.eigenvalues₀ k < ℓ
    · have := block_pair hM hs p (fun _ => ℓ) h k.rev (by rwa [Fin.rev_rev]) (by rwa [Fin.rev_rev])
      rw [Fin.rev_rev] at this; linarith
    · linarith

include hM in
/-- the same for upper bounds -/
theorem block_pair_le (hs : ∀ v, 0 < s v) (p : V → Fin 2) (r : ℝ)
    (h : ∀ v, pw (wt M s) p (p v) v ≤ (r - M v v) * s v ^ 2) (k : Fin (Fintype.card V)) :
    hM.eigenvalues₀ k + hM.eigenvalues₀ k.rev ≤ 2 * r := by
  have hN : (-M).IsHermitian := hM.neg
  have key : ∀ i : Fin (Fintype.card V), hN.eigenvalues₀ i ≤ -hM.eigenvalues₀ i.rev := by
    intro i
    have hi := i.2
    obtain ⟨U, hU, hUq⟩ := exists_high hM i.rev
    refine eigenvalue_le hN i U _ (by rw [hU, Fin.val_rev]; omega) fun x hx => ?_
    rw [neg_mulVec, dotProduct_neg]
    have := hUq x hx; linarith
  have hw : wt (-M) s = wt M s := by funext u v; simp [wt]
  have h1 := block_pair_eq hN hs p (-r) (fun v => by
    rw [hw, neg_apply]; have := h v; linarith) k
  have h2 := key k
  have h3 := key k.rev
  rw [Fin.rev_rev] at h3
  linarith

/-! ### Graphs -/

variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma wt_adj (u v : V) : wt (G.adjMatrix ℝ) (fun _ => 1) u v = a G u v := by
  unfold wt a; rw [SimpleGraph.adjMatrix_apply]
  by_cases h : u = v
  · subst h; simp
  · by_cases h' : G.Adj u v <;> simp [h, h']

lemma wt_lap (u v : V) : wt (G.lapMatrix ℝ) (fun _ => 1) u v = a G u v := by
  unfold wt a
  by_cases h : u = v
  · subst h; simp
  · by_cases h' : G.Adj u v <;>
      simp [h, h', SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]

lemma lapM_diag (v : V) : G.lapMatrix ℝ v v = G.degree v := by
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]

/-- a partition with prescribed integer bounds for the inner degrees (Lovász) -/
lemma cut (r : Fin 2 → V → ℤ) (hr : ∀ v, (G.degree v : ℤ) ≤ r 0 v + r 1 v + 1) :
    ∃ p : V → Fin 2, ∀ v, pw (a G) p (p v) v ≤ r (p v) v := by
  obtain ⟨p, hp⟩ := exists_partition (a_symm G) (fun v => by simp [a])
    (fun j v => (r j v : ℝ))
  refine ⟨p, fun v => ?_⟩
  have h1 := hp v
  rw [sum_a, Fin.sum_univ_two] at h1
  have h2 : (G.degree v : ℝ) ≤ r 0 v + r 1 v + 1 := by exact_mod_cast hr v
  obtain ⟨z, hz⟩ : ∃ z : ℤ, pw (a G) p (p v) v = z := by
    refine ⟨∑ w, if p w = p v ∧ G.Adj v w then 1 else 0, ?_⟩
    rw [pw]; push_cast
    refine sum_congr rfl fun w _ => ?_
    by_cases h1 : p w = p v <;> by_cases h3 : G.Adj v w <;> simp [a, h1, h3]
  push_cast at h1
  have h4 : pw (a G) p (p v) v - r (p v) v ≤ 0 :=
    int_le (z := z - r (p v) v) (by rw [hz]; push_cast; ring) (by linarith)
  linarith

/-- the cut for odd degrees: more than half of the neighbours are on the other side -/
lemma cut_odd (f : V → ℕ) (hf : ∀ v, G.degree v ≤ 2 * f v + 1) :
    ∃ p : V → Fin 2, ∀ v, pw (a G) p (p v) v ≤ f v := by
  obtain ⟨p, hp⟩ := cut G (fun _ v => (f v : ℤ)) (fun v => by have := hf v; push_cast; omega)
  exact ⟨p, fun v => by simpa using hp v⟩

/-- **Theorem A.** `μ_k + μ_{n+1-k} ≥ δ + 1` if `μ_{n+1-k}` is less than an integer `q` with
`2 q ≤ δ + 1`. -/
theorem lap_pair_low (hL : (G.lapMatrix ℝ).IsHermitian) {δ q : ℕ} (hδ : ∀ v, δ ≤ G.degree v)
    (hq : 2 * q ≤ δ + 1) (k : Fin (Fintype.card V)) (h : hL.eigenvalues₀ k.rev < q) :
    (δ : ℝ) + 1 ≤ hL.eigenvalues₀ k + hL.eigenvalues₀ k.rev := by
  let ℓ : Fin 2 → ℤ := ![(q : ℤ), δ + 1 - q]
  obtain ⟨p, hp⟩ := cut G (fun j v => G.degree v - ℓ j) (fun v => by
    have := hδ v; simp only [ℓ, cons_val_zero, cons_val_one]; omega)
  have h2 : (q : ℝ) ≤ δ + 1 - q := by
    have : (2 * q : ℝ) ≤ δ + 1 := by exact_mod_cast hq
    linarith
  have := block_pair hL (s := fun _ => 1) (fun _ => one_pos) p (fun j => (ℓ j : ℝ)) (fun v => by
    have h1 := hp v
    have e : pw (wt (G.lapMatrix ℝ) fun _ => 1) p (p v) v = pw (a G) p (p v) v := by
      simp only [pw, wt_lap]
    rw [e, lapM_diag]; push_cast at h1; linarith) k
    (by simpa [ℓ] using h) (by simp only [ℓ, cons_val_one]; push_cast; linarith)
  simp only [ℓ, cons_val_zero, cons_val_one] at this
  push_cast at this
  linarith

/-- **Theorem A, odd minimum degree**: every `k`. -/
theorem lap_pair_odd (hL : (G.lapMatrix ℝ).IsHermitian) {δ : ℕ} (hδ : ∀ v, δ ≤ G.degree v)
    (ho : Odd δ) (k : Fin (Fintype.card V)) :
    (δ : ℝ) + 1 ≤ hL.eigenvalues₀ k + hL.eigenvalues₀ k.rev := by
  obtain ⟨m, rfl⟩ := ho
  obtain ⟨p, hp⟩ := cut G (fun _ v => (G.degree v : ℤ) - (m + 1)) (fun v => by
    have := hδ v; omega)
  have := block_pair_eq hL (s := fun _ => 1) (fun _ => one_pos) p ((m : ℝ) + 1) (fun v => by
    have h1 := hp v
    have e : pw (wt (G.lapMatrix ℝ) fun _ => 1) p (p v) v = pw (a G) p (p v) v := by
      simp only [pw, wt_lap]
    rw [e, lapM_diag]; push_cast at h1; linarith) k
  push_cast; linarith

/-- **Adjacency matrix, odd maximum degree.** -/
theorem adj_pair_odd (hA : (G.adjMatrix ℝ).IsHermitian) {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (ho : Odd Δ) (k : Fin (Fintype.card V)) :
    |hA.eigenvalues₀ k + hA.eigenvalues₀ k.rev| ≤ (Δ : ℝ) - 1 := by
  obtain ⟨m, rfl⟩ := ho
  obtain ⟨p, hp⟩ := cut_odd G (fun _ => m) hΔ
  have e : ∀ v, pw (wt (G.adjMatrix ℝ) fun _ => 1) p (p v) v = pw (a G) p (p v) v := fun v => by
    simp only [pw, wt_adj]
  have h1 := block_pair_eq hA (s := fun _ => 1) (fun _ => one_pos) p (-(m : ℝ)) (fun v => by
    rw [e]; have := hp v; simpa using this) k
  have h2 := block_pair_le hA (s := fun _ => 1) (fun _ => one_pos) p (m : ℝ) (fun v => by
    rw [e]; have := hp v; simpa using this) k
  rw [abs_le]; push_cast; constructor <;> linarith

/-- **Random walk, all degrees odd.** `N u v = 1 / √(d_u d_v)` for adjacent `u`, `v`. -/
theorem walk_pair_odd {N : Matrix V V ℝ} (hN : N.IsHermitian)
    (hNe : ∀ u v, N u v = a G u v / (√(G.degree u) * √(G.degree v))) {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (ho : ∀ v, Odd (G.degree v)) (k : Fin (Fintype.card V)) :
    hN.eigenvalues₀ k + hN.eigenvalues₀ k.rev ≤ 1 - 1 / (Δ : ℝ) := by
  have dpos : ∀ v, (0 : ℝ) < G.degree v := fun v => by exact_mod_cast (ho v).pos
  have hs : ∀ v, 0 < √(G.degree v : ℝ) := fun v => Real.sqrt_pos.2 (dpos v)
  obtain ⟨p, hp⟩ := cut_odd G (fun v => G.degree v / 2) (fun v => by omega)
  have hw : ∀ u v, wt N (fun v => √(G.degree v : ℝ)) u v = a G u v := fun u v => by
    unfold wt
    split_ifs with h
    · subst h; simp [a]
    · have h1 := hs u; have h2 := hs v
      rw [hNe, abs_of_nonneg (div_nonneg (a_nonneg G u v) (mul_pos h1 h2).le)]
      field_simp
  have := block_pair_le hN hs p ((1 - 1 / (Δ : ℝ)) / 2) (fun v => by
    have e : pw (wt N fun v => √(G.degree v : ℝ)) p (p v) v = pw (a G) p (p v) v := by
      simp only [pw, hw]
    have h0 : N v v = 0 := by rw [hNe]; simp [a]
    rw [e, h0, sub_zero, Real.sq_sqrt (dpos v).le]
    refine (hp v).trans ?_
    obtain ⟨m, hm⟩ := ho v
    have h1 : ((G.degree v / 2 : ℕ) : ℝ) = ((G.degree v : ℝ) - 1) / 2 := by
      rw [show G.degree v / 2 = m by omega, hm]; push_cast; ring
    have h2 : (G.degree v : ℝ) ≤ Δ := by exact_mod_cast hΔ v
    have h3 : (0 : ℝ) < Δ := (dpos v).trans_le h2
    have h4 : 1 / (Δ : ℝ) * G.degree v ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ h3]; linarith
    rw [h1]; linarith) k
  linarith

/-- **Laplacian and adjacency matrix, all degrees odd**: `μ_k ≥ λ_k + 1` for every `k`. -/
theorem lap_ge_succ (hA : (G.adjMatrix ℝ).IsHermitian) (hL : (G.lapMatrix ℝ).IsHermitian)
    (ho : ∀ v, Odd (G.degree v)) (k : Fin (Fintype.card V)) :
    hA.eigenvalues₀ k + 1 ≤ hL.eigenvalues₀ k := by
  obtain ⟨p, hp⟩ := cut_odd G (fun v => G.degree v / 2) (fun v => by omega)
  let D : (V → ℝ) → ℝ := fun x => ∑ v, (G.degree v : ℝ) * (x v * x v)
  -- the blocks of `A`
  let K : Matrix V V ℝ := G.adjMatrix ℝ - diagonal fun v => ((G.degree v : ℝ) - 1) / 2
  have hK : K.IsHermitian := hA.sub (isHermitian_diagonal _)
  have hwK : ∀ u v, wt K (fun _ => 1) u v = a G u v := fun u v => by
    rw [← wt_adj]; unfold wt
    split_ifs with h
    · rfl
    · simp [K, diagonal_apply_ne _ h]
  have diagForm : ∀ (c x : V → ℝ), x ⬝ᵥ (diagonal c) *ᵥ x = ∑ v, c v * (x v * x v) := fun c x =>
    sum_congr rfl fun v _ => by rw [mulVec_diagonal]; ring
  have bl : ∀ (j : Fin 2) (x : V → ℝ), x ∈ Wj p j →
      2 * (x ⬝ᵥ G.adjMatrix ℝ *ᵥ x) ≤ D x - x ⬝ᵥ x := by
    intro j x hx
    have h1 := block_quad (c := 0) hK (s := fun _ => 1) (fun _ => one_pos) (fun v hv => by
      have e : pw (wt K fun _ => 1) p j v = pw (a G) p (p v) v := by simp only [pw, hwK, hv]
      have h2 := hp v
      obtain ⟨m, hm⟩ := ho v
      have h3 : ((G.degree v / 2 : ℕ) : ℝ) = ((G.degree v : ℝ) - 1) / 2 := by
        rw [show G.degree v / 2 = m by omega, hm]; push_cast; ring
      have h4 : K v v = -(((G.degree v : ℝ) - 1) / 2) := by simp [K]
      rw [e, h4]; rw [h3] at h2; linarith) hx
    rw [show K = G.adjMatrix ℝ - diagonal fun v => ((G.degree v : ℝ) - 1) / 2 from rfl,
      sub_mulVec, dotProduct_sub, diagForm, zero_mul] at h1
    have h5 : ∑ v, ((G.degree v : ℝ) - 1) / 2 * (x v * x v) = (D x - x ⬝ᵥ x) / 2 := by
      simp only [D, dotProduct, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun v _ => by ring
    rw [h5] at h1; linarith
  have lapForm : ∀ x, x ⬝ᵥ G.lapMatrix ℝ *ᵥ x = D x - x ⬝ᵥ G.adjMatrix ℝ *ᵥ x := fun x => by
    rw [SimpleGraph.lapMatrix, sub_mulVec, dotProduct_sub, SimpleGraph.degMatrix, diagForm]
  obtain ⟨U, hU, hUq⟩ := exists_high hA k
  have inj := flip_inj p (one_ne_zero (α := ℝ)) (one_ne_zero (α := ℝ))
  refine le_eigenvalue hL k (U.map (flip p 1 1)) _ (by
    rw [← (Submodule.equivMapOfInjective _ inj U).finrank_eq, hU]; omega) ?_
  rintro _ ⟨u, hu, rfl⟩
  have e := flip_form hA p 1 1 u
  have b0 := bl 0 _ (side_mem p 0 u)
  have b1 := bl 1 _ (side_mem p 1 u)
  have q := hUq u hu
  have hD : D (flip p 1 1 u) = D (side p 0 u) + D (side p 1 u) := by
    simp only [D, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have : p v = 0 ∨ p v = 1 := by omega
    rcases this with h | h <;> simp [flip_apply, side, h]
  rw [side_dot p u] at q
  rw [lapForm, hD, flip_dot]
  linarith

end EigenvaluePairs

#print axioms EigenvaluePairs.block_pair
#print axioms EigenvaluePairs.lap_pair_low
#print axioms EigenvaluePairs.lap_pair_odd
#print axioms EigenvaluePairs.adj_pair_odd
#print axioms EigenvaluePairs.walk_pair_odd
#print axioms EigenvaluePairs.lap_ge_succ
