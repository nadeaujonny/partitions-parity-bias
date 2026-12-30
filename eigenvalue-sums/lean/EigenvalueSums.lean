import EigenvaluePairs

open Finset Matrix

noncomputable section

/-!
# Sums of eigenvalues of a symmetric matrix

`hM.eigenvalues₀ i` is the `i`-th largest eigenvalue of the real symmetric matrix `M`, counted from `0`,
and `n = card V`. With indices counted from `1`, the condition `n * (m - 1) < ∑ (i j + 1)` says that
the sum of the `m` indices is at least `(m - 1) n + 1`, and `∑ i j < n` that it is at most `n + m - 1`.

* `exists_partition`: Lovász's partition argument for weights.
* `sum_eig_le`, `le_sum_eig`: the general bounds, with a positive weight vector `s`.
* `sum_eig_le_radius`: `∑ λ_{i j} ≤ λ_max(B)` for zero diagonal and `|M u v| ≤ B u v`.
* `graph_sum_le`, `graph_pair`: for graphs `∑ λ_{i j} ≤ λ_1` and `|λ_k + λ_{n+1-k}| ≤ λ_1`.
* `graph_ceil`, `lap_floor`: the forms with integers for graphs, `∑ ⌈λ_{i j}⌉ ≤ Δ`, and
  `∑ ⌊μ_{i j}⌋ ≥ (m - 1) δ` for the Laplacian.
* `lap_ge`, `lap_ge_ceil`: `λ_k(L) ≥ λ_k(M)`, and `μ_k ≥ ⌈λ_k⌉` for every graph.
* `chain_pair_sum`: reversible Markov chains.

The proof and the code were written with Claude (Anthropic).
-/

namespace EigenvaluePairs

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}

/-! ### The partition -/

/-- the weight from `v` to part `j` -/
def pw (b : V → V → ℝ) (p : V → Fin m) (j : Fin m) (v : V) : ℝ := ∑ w, if p w = j then b v w else 0

/-- twice the inner weight, minus the thresholds -/
def Phi (b : V → V → ℝ) (t : Fin m → V → ℝ) (p : V → Fin m) : ℝ :=
  ∑ v, pw b p (p v) v - 2 * ∑ v, t (p v) v

lemma pw_split {b : V → V → ℝ} (h0 : ∀ v, b v v = 0) (p : V → Fin m) (j : Fin m) (v : V) :
    pw b p j v = ∑ w ∈ univ.erase v, if p w = j then b v w else 0 := by
  rw [pw, ← add_sum_erase _ _ (mem_univ v)]; simp [h0]

lemma phi_split {b : V → V → ℝ} (hb : ∀ u v, b u v = b v u) (h0 : ∀ v, b v v = 0)
    (t : Fin m → V → ℝ) (p : V → Fin m) (v : V) :
    Phi b t p = 2 * (pw b p (p v) v - t (p v) v)
      + (∑ x ∈ univ.erase v, ∑ w ∈ univ.erase v, (if p w = p x then b x w else 0)
        - 2 * ∑ x ∈ univ.erase v, t (p x) x) := by
  have h1 : ∑ x, pw b p (p x) x = pw b p (p v) v
      + ∑ x ∈ univ.erase v, ((if p v = p x then b x v else 0)
        + ∑ w ∈ univ.erase v, if p w = p x then b x w else 0) := by
    rw [← add_sum_erase _ _ (mem_univ v)]
    congr 1
    exact sum_congr rfl fun x _ => by rw [pw, ← add_sum_erase _ _ (mem_univ v)]
  have h2 : ∑ x ∈ univ.erase v, (if p v = p x then b x v else 0) = pw b p (p v) v := by
    rw [pw_split h0]
    exact sum_congr rfl fun x _ => by rw [hb x v]; simp only [eq_comm]
  rw [Phi, h1, sum_add_distrib, h2, ← add_sum_erase univ (fun x => t (p x) x) (mem_univ v)]
  ring

/-- **The partition.** In a minimal partition no vertex gains by moving; so its own part exceeds its
threshold by at most the average. -/
theorem exists_partition [Nonempty (Fin m)] {b : V → V → ℝ} (hb : ∀ u v, b u v = b v u)
    (h0 : ∀ v, b v v = 0) (t : Fin m → V → ℝ) :
    ∃ p : V → Fin m, ∀ v, m * (pw b p (p v) v - t (p v) v) ≤ ∑ w, b v w - ∑ j, t j v := by
  obtain ⟨p, hp⟩ := Finite.exists_min (Phi b t)
  refine ⟨p, fun v => ?_⟩
  have key : ∀ j, pw b p (p v) v - t (p v) v ≤ pw b p j v - t j v := by
    intro j
    have h := hp (Function.update p v j)
    rw [phi_split hb h0 t p v, phi_split hb h0 t (Function.update p v j) v] at h
    have e0 : ∀ x ∈ univ.erase v, Function.update p v j x = p x := fun x hx =>
      Function.update_of_ne (ne_of_mem_erase hx) _ _
    have e1 : pw b (Function.update p v j) j v = pw b p j v := by
      rw [pw_split h0, pw_split h0]
      exact sum_congr rfl fun x hx => by rw [e0 x hx]
    have e2 : ∑ x ∈ univ.erase v, ∑ w ∈ univ.erase v,
        (if Function.update p v j w = Function.update p v j x then b x w else 0)
        = ∑ x ∈ univ.erase v, ∑ w ∈ univ.erase v, (if p w = p x then b x w else 0) :=
      sum_congr rfl fun x hx => sum_congr rfl fun w hw => by rw [e0 x hx, e0 w hw]
    have e3 : ∑ x ∈ univ.erase v, t (Function.update p v j x) x = ∑ x ∈ univ.erase v, t (p x) x :=
      sum_congr rfl fun x hx => by rw [e0 x hx]
    rw [e2, e3, Function.update_self, e1] at h
    linarith
  have hs : ∑ j, pw b p j v = ∑ w, b v w := by
    simp only [pw]; rw [sum_comm]
    exact sum_congr rfl fun w _ => by simp
  calc (m : ℝ) * (pw b p (p v) v - t (p v) v) = ∑ _j : Fin m, (pw b p (p v) v - t (p v) v) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ j, (pw b p j v - t j v) := sum_le_sum fun j _ => key j
    _ = _ := by rw [sum_sub_distrib, hs]

/-! ### Blocks -/

/-- the weights `|M u v| s u s v` outside of the diagonal -/
def wt (M : Matrix V V ℝ) (s : V → ℝ) (u v : V) : ℝ := if u = v then 0 else |M u v| * s u * s v

lemma wt_symm {M : Matrix V V ℝ} (hM : M.IsHermitian) (s : V → ℝ) (u v : V) :
    wt M s u v = wt M s v u := by
  have : M u v = M v u := by simpa using hM.apply v u
  unfold wt; rw [this]; simp only [eq_comm (a := u)]; split_ifs <;> ring

lemma wt_self (M : Matrix V V ℝ) (s : V → ℝ) (v : V) : wt M s v v = 0 := by simp [wt]

/-- the vectors that vanish outside of part `j` -/
def Wj (p : V → Fin m) (j : Fin m) : Submodule ℝ (V → ℝ) where
  carrier := {x | ∀ v, p v ≠ j → x v = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy v hv => by simp [hx v hv, hy v hv]
  smul_mem' := fun k x hx v hv => by simp [hx v hv]

lemma finrank_Wj (p : V → Fin m) (j : Fin m) :
    #{v | p v = j} ≤ Module.finrank ℝ (Wj p j) := by
  let f : ({v // p v = j} → ℝ) →ₗ[ℝ] Wj p j :=
    { toFun := fun x => ⟨fun v => if h : p v = j then x ⟨v, h⟩ else 0, fun v hv => by simp [hv]⟩
      map_add' := fun x y => by ext v; by_cases h : p v = j <;> simp [h]
      map_smul' := fun k x => by ext v; by_cases h : p v = j <;> simp [h] }
  have hf : Function.Injective f := by
    intro x y h
    funext ⟨v, hv⟩
    have := congrFun (congrArg Subtype.val h) v
    simpa [f, hv] using this
  have := LinearMap.finrank_le_finrank_of_injective hf
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype] at this

/-- Gershgorin's bound for the form on a block -/
lemma block_quad {M : Matrix V V ℝ} (hM : M.IsHermitian) {s : V → ℝ} (hs : ∀ v, 0 < s v)
    {p : V → Fin m} {j : Fin m} {c : ℝ}
    (h : ∀ v, p v = j → pw (wt M s) p j v ≤ (c - M v v) * s v ^ 2) {x : V → ℝ} (hx : x ∈ Wj p j) :
    x ⬝ᵥ M *ᵥ x ≤ c * (x ⬝ᵥ x) := by
  let u : V → ℝ := fun v => x v / s v
  have xu : ∀ v, x v = s v * u v := fun v => by have := (hs v).ne'; simp only [u]; field_simp
  have u0 : ∀ v, p v ≠ j → u v = 0 := fun v hv => by simp [u, hx v hv]
  let e : V → V → ℝ := fun v w => if p v = j ∧ p w = j then wt M s v w else 0
  have es : ∀ v w, e v w = e w v := fun v w => by
    simp only [e, wt_symm hM s v w, and_comm]
  have term : ∀ v w, x v * (M v w * x w)
      ≤ (if v = w then M v v * x v ^ 2 else 0) + (e v w * u v ^ 2 / 2 + e v w * u w ^ 2 / 2) := by
    intro v w
    by_cases hvw : v = w
    · subst hvw; simp only [e, wt_self, ite_self, if_true]; exact le_of_eq (by ring)
    · rw [if_neg hvw]
      by_cases hv : p v = j
      · by_cases hw : p w = j
        · have hsv := hs v; have hsw := hs w
          simp only [e, hv, hw, and_self, if_true, wt, if_neg hvw]
          rw [xu v, xu w]
          have h1 : M v w * (u v * u w) ≤ |M v w| * ((u v ^ 2 + u w ^ 2) / 2) := by
            calc M v w * (u v * u w) ≤ |M v w * (u v * u w)| := le_abs_self _
              _ = |M v w| * |u v * u w| := abs_mul _ _
              _ ≤ _ := by
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u v - u w), sq_nonneg (u v + u w)]
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hsv hsw).le
          linarith
        · simp [e, hw, hx w hw]
      · simp [e, hv, hx v hv]
  have hsum : ∑ v, ∑ w, e v w * u w ^ 2 = ∑ v, ∑ w, e v w * u v ^ 2 := by
    rw [sum_comm]; exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [es]
  calc x ⬝ᵥ M *ᵥ x = ∑ v, ∑ w, x v * (M v w * x w) := by
        simp only [dotProduct, mulVec, mul_sum]
    _ ≤ ∑ v, ∑ w, ((if v = w then M v v * x v ^ 2 else 0)
          + (e v w * u v ^ 2 / 2 + e v w * u w ^ 2 / 2)) :=
        sum_le_sum fun v _ => sum_le_sum fun w _ => term v w
    _ = ∑ v, (M v v * x v ^ 2 + ∑ w, e v w * u v ^ 2) := by
        simp only [sum_add_distrib, ← sum_div, hsum]
        simp
    _ ≤ ∑ v, c * (x v * x v) := by
        refine sum_le_sum fun v _ => ?_
        by_cases hv : p v = j
        · have h1 : ∑ w, e v w * u v ^ 2 = pw (wt M s) p j v * u v ^ 2 := by
            rw [← sum_mul, pw]; simp only [e, hv, true_and]
          have h2 := mul_le_mul_of_nonneg_right (h v hv) (sq_nonneg (u v))
          rw [h1, xu v]; nlinarith
        · have h1 : ∑ w, e v w * u v ^ 2 = 0 := sum_eq_zero fun w _ => by simp [e, hv]
          rw [h1, hx v hv]; simp
    _ = _ := by rw [← mul_sum]; rfl

lemma sum_fiber (p : V → Fin m) : ∑ j, #{v | p v = j} = Fintype.card V := by
  rw [← card_univ]
  exact (card_eq_sum_card_fiberwise fun v _ => mem_coe.2 (mem_univ (p v))).symm

/-- one of the eigenvalues is at most the bound of its block -/
lemma exists_le {M : Matrix V V ℝ} (hM : M.IsHermitian) {s : V → ℝ} (hs : ∀ v, 0 < s v)
    (p : V → Fin m) (c : Fin m → ℝ)
    (h : ∀ v, pw (wt M s) p (p v) v ≤ (c (p v) - M v v) * s v ^ 2)
    (i : Fin m → Fin (Fintype.card V)) (hi : Fintype.card V * (m - 1) < ∑ j, ((i j : ℕ) + 1)) :
    ∃ j, hM.eigenvalues₀ (i j) ≤ c j := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ j, #{v | p v = j} + ((i j : ℕ) + 1) ≤ Fintype.card V := by
    intro j
    by_contra h2
    refine absurd (eigenvalue_le hM (i j) (Wj p j) (c j) ?_ fun x hx => ?_) (not_le.2 (hcon j))
    · have := finrank_Wj p j; omega
    · exact block_quad hM hs (fun v hv => by have := h v; rwa [hv] at this) hx
  have h2 := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin m))) => h1 j
  rw [sum_add_distrib, sum_fiber, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  rcases m with _ | k
  · simp at hi
  · simp only [Nat.add_sub_cancel] at hi
    have : (k + 1) * Fintype.card V = Fintype.card V * k + Fintype.card V := by ring
    omega

/-- one of the eigenvalues is at least the bound of its block -/
lemma exists_ge {M : Matrix V V ℝ} (hM : M.IsHermitian) {s : V → ℝ} (hs : ∀ v, 0 < s v)
    (p : V → Fin m) (c : Fin m → ℝ)
    (h : ∀ v, pw (wt M s) p (p v) v ≤ (M v v - c (p v)) * s v ^ 2)
    (i : Fin m → Fin (Fintype.card V)) (hi : ∑ j, (i j : ℕ) < Fintype.card V) :
    ∃ j, c j ≤ hM.eigenvalues₀ (i j) := by
  by_contra hcon
  push Not at hcon
  have hN : (-M).IsHermitian := hM.neg
  have hw : wt (-M) s = wt M s := by funext u v; simp [wt]
  have h1 : ∀ j, #{v | p v = j} ≤ (i j : ℕ) := by
    intro j
    by_contra h2
    refine absurd (le_eigenvalue hM (i j) (Wj p j) (c j) ?_ fun x hx => ?_) (not_le.2 (hcon j))
    · have := finrank_Wj p j; omega
    · have := block_quad (c := -c j) hN hs (fun v hv => by
        have := h v; rw [hv] at this; rw [hw, neg_apply]; linarith) hx
      rw [neg_mulVec, dotProduct_neg] at this
      linarith
  have h2 := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin m))) => h1 j
  rw [sum_fiber] at h2
  omega

lemma sum_wt (M : Matrix V V ℝ) (s : V → ℝ) (v : V) :
    ∑ w, wt M s v w = s v * ∑ w ∈ univ.erase v, |M v w| * s w := by
  rw [← add_sum_erase _ _ (mem_univ v), wt_self, zero_add, mul_sum]
  exact sum_congr rfl fun w hw => by rw [wt, if_neg (ne_of_mem_erase hw).symm]; ring

/-- **Theorem 1**, upper bound. -/
theorem sum_eig_le {M : Matrix V V ℝ} (hM : M.IsHermitian) {s : V → ℝ} (hs : ∀ v, 0 < s v) {C : ℝ}
    (hC : ∀ v, m * M v v * s v + ∑ w ∈ univ.erase v, |M v w| * s w ≤ C * s v)
    (i : Fin m → Fin (Fintype.card V)) (hi : Fintype.card V * (m - 1) < ∑ j, ((i j : ℕ) + 1)) :
    ∑ j, hM.eigenvalues₀ (i j) ≤ C := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at hi
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  by_contra hcon
  push Not at hcon
  set S := ∑ j, hM.eigenvalues₀ (i j)
  let c : Fin m → ℝ := fun j => hM.eigenvalues₀ (i j) - (S - C) / m
  have hc : ∑ j, c j = C := by
    simp only [c, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  obtain ⟨p, hp⟩ := exists_partition (wt_symm hM s) (wt_self M s)
    (fun j v => (c j - M v v) * s v ^ 2)
  obtain ⟨j, hj⟩ := exists_le hM hs p c (fun v => by
    have h1 := hp v
    have h2 : ∑ j, (c j - M v v) * s v ^ 2 = (C - m * M v v) * s v ^ 2 := by
      rw [← sum_mul, sum_sub_distrib, hc]; simp
    rw [h2, sum_wt] at h1
    have h3 := mul_le_mul_of_nonneg_left (hC v) (hs v).le
    have h4 : (m : ℝ) * (pw (wt M s) p (p v) v - (c (p v) - M v v) * s v ^ 2) ≤ 0 := by nlinarith
    have := nonpos_of_mul_nonpos_right h4 hm'
    linarith) i hi
  have : 0 < (S - C) / m := div_pos (by linarith) hm'
  simp only [c] at hj
  linarith

/-- **Theorem 1**, lower bound. -/
theorem le_sum_eig {M : Matrix V V ℝ} (hM : M.IsHermitian) {s : V → ℝ} (hs : ∀ v, 0 < s v)
    (hm : 0 < m) {C : ℝ}
    (hC : ∀ v, C * s v ≤ m * M v v * s v - ∑ w ∈ univ.erase v, |M v w| * s w)
    (i : Fin m → Fin (Fintype.card V)) (hi : ∑ j, (i j : ℕ) < Fintype.card V) :
    C ≤ ∑ j, hM.eigenvalues₀ (i j) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  by_contra hcon
  push Not at hcon
  set S := ∑ j, hM.eigenvalues₀ (i j)
  let c : Fin m → ℝ := fun j => hM.eigenvalues₀ (i j) + (C - S) / m
  have hc : ∑ j, c j = C := by
    simp only [c, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  obtain ⟨p, hp⟩ := exists_partition (wt_symm hM s) (wt_self M s)
    (fun j v => (M v v - c j) * s v ^ 2)
  obtain ⟨j, hj⟩ := exists_ge hM hs p c (fun v => by
    have h1 := hp v
    have h2 : ∑ j, (M v v - c j) * s v ^ 2 = (m * M v v - C) * s v ^ 2 := by
      rw [← sum_mul, sum_sub_distrib, hc]; simp
    rw [h2, sum_wt] at h1
    have h3 := mul_le_mul_of_nonneg_left (hC v) (hs v).le
    have h4 : (m : ℝ) * (pw (wt M s) p (p v) v - (M v v - c (p v)) * s v ^ 2) ≤ 0 := by nlinarith
    have := nonpos_of_mul_nonpos_right h4 hm'
    linarith) i hi
  have : 0 < (C - S) / m := div_pos (by linarith) hm'
  simp only [c] at hj
  linarith

/-! ### The largest eigenvalue as the bound -/

/-- for `C` above the form of a nonnegative matrix there is a positive `s` with `B s ≤ C s` -/
lemma exists_super {B : Matrix V V ℝ} (hB : B.IsHermitian) (h0 : ∀ u v, 0 ≤ B u v) {ρ C : ℝ}
    (hρ : ∀ x : V → ℝ, x ⬝ᵥ B *ᵥ x ≤ ρ * (x ⬝ᵥ x)) (hC : ρ < C) (hC0 : 0 < C) :
    ∃ s : V → ℝ, (∀ v, 0 < s v) ∧ ∀ v, ∑ w, B v w * s w ≤ C * s v := by
  let L : (V → ℝ) →ₗ[ℝ] (V → ℝ) := C • LinearMap.id - B.mulVecLin
  have hL : ∀ x v, L x v = C * x v - ∑ w, B v w * x w := fun x v => by
    simp [L, mulVec, dotProduct]
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : B *ᵥ x = C • x := by
      funext v; have := congrFun hx v; rw [hL] at this
      simp only [Pi.zero_apply] at this
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]; linarith
    have h2 := hρ x
    rw [h1, dotProduct_smul, smul_eq_mul] at h2
    have h3 : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg _
    exact dotProduct_self_eq_zero.1 (by nlinarith)
  obtain ⟨s, hs⟩ := LinearMap.surjective_of_injective inj (fun _ => 1)
  have e : ∀ v, C * s v = 1 + ∑ w, B v w * s w := fun v => by
    have := congrFun hs v; rw [hL] at this; linarith
  -- the negative part vanishes
  let q : V → ℝ := fun v => max (-(s v)) 0
  have q0 : ∀ v, 0 ≤ q v := fun v => le_max_right _ _
  have qs : ∀ v, -(s v) ≤ q v := fun v => le_max_left _ _
  have qq : ∀ v, q v * s v = -(q v * q v) := fun v => by
    rcases le_total 0 (-(s v)) with h | h
    · have : q v = -(s v) := max_eq_left h
      rw [this]; ring
    · have : q v = 0 := max_eq_right h
      rw [this]; ring
  have h1 : C * (q ⬝ᵥ q) ≤ q ⬝ᵥ B *ᵥ q := by
    simp only [dotProduct, mulVec, mul_sum]
    refine sum_le_sum fun v _ => ?_
    have h2 : C * (q v * q v) = -(q v) - ∑ w, q v * (B v w * s w) := by
      rw [← mul_sum]; linear_combination C * qq v - q v * e v
    have h3 : -∑ w, q v * (B v w * s w) ≤ ∑ w, q v * (B v w * q w) := by
      rw [← sum_neg_distrib]
      refine sum_le_sum fun w _ => ?_
      have := mul_le_mul_of_nonneg_left (qs w) (mul_nonneg (q0 v) (h0 v w))
      linarith
    have := q0 v
    linarith
  have h2 := hρ q
  have h3 : 0 ≤ q ⬝ᵥ q := sum_nonneg fun i _ => mul_self_nonneg _
  have h4 : q = 0 := dotProduct_self_eq_zero.1 (by nlinarith)
  have s0 : ∀ v, 0 ≤ s v := fun v => by
    have := qs v; rw [h4] at this; simp only [Pi.zero_apply] at this; linarith
  refine ⟨s, fun v => ?_, fun v => by rw [e v]; linarith⟩
  have : 0 ≤ ∑ w, B v w * s w := sum_nonneg fun w _ => mul_nonneg (h0 v w) (s0 w)
  have h5 := e v
  by_contra h
  have h6 : s v = 0 := le_antisymm (not_lt.1 h) (s0 v)
  have h7 : C * s v = 0 := by rw [h6, mul_zero]
  linarith

lemma form_le {B : Matrix V V ℝ} (hB : B.IsHermitian) (h : 0 < Fintype.card V) (x : V → ℝ) :
    x ⬝ᵥ B *ᵥ x ≤ hB.eigenvalues₀ ⟨0, h⟩ * (x ⬝ᵥ x) := by
  obtain ⟨U, h1, h2⟩ := exists_low hB ⟨0, h⟩
  have : U = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using h1)
  exact h2 x (this ▸ Submodule.mem_top)

lemma top_nonneg {B : Matrix V V ℝ} (hB : B.IsHermitian) (h0 : ∀ u v, 0 ≤ B u v)
    (h : 0 < Fintype.card V) : 0 ≤ hB.eigenvalues₀ ⟨0, h⟩ := by
  have h1 := form_le hB h (fun _ => 1)
  have h2 : 0 ≤ (fun _ : V => (1 : ℝ)) ⬝ᵥ B *ᵥ (fun _ => 1) := by
    simp only [dotProduct, mulVec, one_mul, mul_one]
    exact sum_nonneg fun u _ => sum_nonneg fun v _ => h0 u v
  have h3 : (fun _ : V => (1 : ℝ)) ⬝ᵥ (fun _ => 1) = Fintype.card V := by simp [dotProduct]
  have h4 : (0 : ℝ) < Fintype.card V := by exact_mod_cast h
  rw [h3] at h1
  by_contra h5
  push Not at h5
  nlinarith

/-- **Theorem 2.** If `M` has zero diagonal and `|M u v| ≤ B u v`, then `m` eigenvalues of `M` with
large indices have a sum of at most the largest eigenvalue of `B`. -/
theorem sum_eig_le_radius {M B : Matrix V V ℝ} (hM : M.IsHermitian) (hB : B.IsHermitian)
    (hd : ∀ v, M v v = 0) (hMB : ∀ u v, |M u v| ≤ B u v) (h : 0 < Fintype.card V)
    (i : Fin m → Fin (Fintype.card V)) (hi : Fintype.card V * (m - 1) < ∑ j, ((i j : ℕ) + 1)) :
    ∑ j, hM.eigenvalues₀ (i j) ≤ hB.eigenvalues₀ ⟨0, h⟩ := by
  have h0 : ∀ u v, 0 ≤ B u v := fun u v => (abs_nonneg _).trans (hMB u v)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hρ := top_nonneg hB h0 h
  obtain ⟨s, hs, hsB⟩ := exists_super hB h0 (form_le hB h)
    (show _ < hB.eigenvalues₀ ⟨0, h⟩ + ε by linarith) (by linarith)
  refine sum_eig_le hM hs (fun v => ?_) i hi
  rw [hd, mul_zero, zero_mul, zero_add]
  refine le_trans ?_ (hsB v)
  calc _ ≤ ∑ w ∈ univ.erase v, B v w * s w :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hMB v w) (hs w).le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun w _ _ => mul_nonneg (h0 v w) (hs w).le

/-- **Theorem 2**, lower bound. -/
theorem radius_le_sum_eig {M B : Matrix V V ℝ} (hM : M.IsHermitian) (hB : B.IsHermitian)
    (hd : ∀ v, M v v = 0) (hMB : ∀ u v, |M u v| ≤ B u v) (h : 0 < Fintype.card V) (hm : 0 < m)
    (i : Fin m → Fin (Fintype.card V)) (hi : ∑ j, (i j : ℕ) < Fintype.card V) :
    -hB.eigenvalues₀ ⟨0, h⟩ ≤ ∑ j, hM.eigenvalues₀ (i j) := by
  have h0 : ∀ u v, 0 ≤ B u v := fun u v => (abs_nonneg _).trans (hMB u v)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hρ := top_nonneg hB h0 h
  obtain ⟨s, hs, hsB⟩ := exists_super hB h0 (form_le hB h)
    (show _ < hB.eigenvalues₀ ⟨0, h⟩ + ε by linarith) (by linarith)
  have := le_sum_eig hM hs hm (C := -(hB.eigenvalues₀ ⟨0, h⟩ + ε)) (fun v => by
    rw [hd, mul_zero, zero_mul, zero_sub, neg_mul, neg_le_neg_iff]
    refine le_trans ?_ (hsB v)
    calc _ ≤ ∑ w ∈ univ.erase v, B v w * s w :=
          sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hMB v w) (hs w).le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun w _ _ => mul_nonneg (h0 v w) (hs w).le) i hi
  linarith

/-! ### Graphs -/

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- the sum of the eigenvalues with the numbers `i j` is at most `λ₁` -/
theorem graph_sum_le (hA : (G.adjMatrix ℝ).IsHermitian) (h : 0 < Fintype.card V)
    (i : Fin m → Fin (Fintype.card V)) (hi : Fintype.card V * (m - 1) < ∑ j, ((i j : ℕ) + 1)) :
    ∑ j, hA.eigenvalues₀ (i j) ≤ hA.eigenvalues₀ ⟨0, h⟩ :=
  sum_eig_le_radius hA hA (fun v => by simp) (fun u v => by
    rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp) h i hi

/-- `|λ_k + λ_{n+1-k}| ≤ λ₁` for every graph and every `k` -/
theorem graph_pair (hA : (G.adjMatrix ℝ).IsHermitian) (h : 0 < Fintype.card V)
    (k : Fin (Fintype.card V)) :
    |hA.eigenvalues₀ k + hA.eigenvalues₀ k.rev| ≤ hA.eigenvalues₀ ⟨0, h⟩ := by
  have hk := k.2
  have e : ∑ j, hA.eigenvalues₀ (![k, k.rev] j) = hA.eigenvalues₀ k + hA.eigenvalues₀ k.rev := by
    simp [Fin.sum_univ_two]
  have hle : ∀ u v, |G.adjMatrix ℝ u v| ≤ G.adjMatrix ℝ u v := fun u v => by
    rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  rw [abs_le, ← e]
  constructor
  · refine radius_le_sum_eig hA hA (fun v => by simp) hle h two_pos _ ?_
    simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, Fin.val_rev]; omega
  · refine graph_sum_le G hA h _ ?_
    rw [show Fintype.card V * (2 - 1) = Fintype.card V by simp]
    simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, Fin.val_rev]; omega

/-- a real number below an integer plus one, for integers -/
lemma int_le {a : ℝ} {z : ℤ} (hz : a = z) (h : a < 1) : a ≤ 0 := by
  rw [hz] at h ⊢; have : z < 1 := by exact_mod_cast h
  exact_mod_cast (by omega : z ≤ 0)

lemma pw_int {M : Matrix V V ℝ} (hM : ∀ u v, u ≠ v → |M u v| = a G u v) (p : V → Fin m) (j : Fin m)
    (v : V) : ∃ z : ℤ, pw (wt M fun _ => 1) p j v = z := by
  refine ⟨∑ w, if p w = j ∧ v ≠ w ∧ G.Adj v w then 1 else 0, ?_⟩
  rw [pw]; push_cast
  refine sum_congr rfl fun w _ => ?_
  by_cases h1 : p w = j <;> by_cases h2 : v = w <;> by_cases h3 : G.Adj v w <;>
    simp_all [wt, a]

lemma sum_wt_graph {M : Matrix V V ℝ} (hM : ∀ u v, u ≠ v → |M u v| = a G u v) (v : V) :
    ∑ w, wt M (fun _ => 1) v w = G.degree v := by
  rw [← sum_a G v]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : v = w
  · subst h; simp [wt, a]
  · simp [wt, h, hM v w h]

/-- **Theorem 4**, adjacency matrix: the values rounded up of `m` eigenvalues with large indices have a
sum of at most the maximum degree. -/
theorem graph_ceil (hA : (G.adjMatrix ℝ).IsHermitian) {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (i : Fin m → Fin (Fintype.card V)) (hi : Fintype.card V * (m - 1) < ∑ j, ((i j : ℕ) + 1)) :
    ∑ j, ⌈hA.eigenvalues₀ (i j)⌉ ≤ Δ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at hi
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hw : ∀ u v, u ≠ v → |G.adjMatrix ℝ u v| = a G u v := fun u v _ => by
    rw [SimpleGraph.adjMatrix_apply, a]; split_ifs <;> simp
  by_contra hcon
  push Not at hcon
  let c : Fin m → ℝ := fun j => ((⌈hA.eigenvalues₀ (i j)⌉ - 1 : ℤ) : ℝ)
  obtain ⟨p, hp⟩ := exists_partition (wt_symm hA fun _ => 1) (wt_self _ _) (fun j _ => c j)
  obtain ⟨j, hj⟩ := exists_le hA (s := fun _ => 1) (fun _ => one_pos) p c (fun v => by
    have h1 := hp v
    rw [sum_wt_graph G hw] at h1
    have h2 : (Δ : ℝ) + 1 - m ≤ ∑ j, c j := by
      have : ((Δ : ℤ) : ℝ) + 1 ≤ ((∑ j, ⌈hA.eigenvalues₀ (i j)⌉ : ℤ) : ℝ) := by exact_mod_cast hcon
      simp only [c, Int.cast_sub, sum_sub_distrib, Int.cast_one, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast at this ⊢
      linarith
    have h3 : (G.degree v : ℝ) ≤ Δ := by exact_mod_cast hΔ v
    obtain ⟨z, hz⟩ := pw_int G hw p (p v) v
    have h4 : pw (wt (G.adjMatrix ℝ) fun _ => 1) p (p v) v - c (p v) ≤ 0 := by
      refine int_le (z := z - (⌈hA.eigenvalues₀ (i (p v))⌉ - 1)) (by rw [hz]; push_cast [c]; ring) ?_
      by_contra h5
      push Not at h5
      nlinarith
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, if_false]
    linarith) i hi
  have := Int.ceil_lt_add_one (hA.eigenvalues₀ (i j))
  have h5 : c j < hA.eigenvalues₀ (i j) := by simp only [c]; push_cast; linarith
  linarith

/-- **Theorem 4**, Laplacian: the values rounded down of `m` eigenvalues with small indices have a sum
of at least `(m - 1) δ`. -/
theorem lap_floor (hL : (G.lapMatrix ℝ).IsHermitian) {δ : ℕ} (hδ : ∀ v, δ ≤ G.degree v) (hm : 0 < m)
    (i : Fin m → Fin (Fintype.card V)) (hi : ∑ j, (i j : ℕ) < Fintype.card V) :
    ((m : ℤ) - 1) * δ ≤ ∑ j, ⌊hL.eigenvalues₀ (i j)⌋ := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hw : ∀ u v, u ≠ v → |G.lapMatrix ℝ u v| = a G u v := fun u v h => by
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, diagonal_apply_ne _ h,
      SimpleGraph.adjMatrix_apply, a]; split_ifs <;> simp
  have hdiag : ∀ v, G.lapMatrix ℝ v v = G.degree v := fun v => by
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  by_contra hcon
  push Not at hcon
  let c : Fin m → ℝ := fun j => ((⌊hL.eigenvalues₀ (i j)⌋ + 1 : ℤ) : ℝ)
  obtain ⟨p, hp⟩ := exists_partition (wt_symm hL fun _ => 1) (wt_self _ _)
    (fun j v => (G.degree v : ℝ) - c j)
  obtain ⟨j, hj⟩ := exists_ge hL (s := fun _ => 1) (fun _ => one_pos) p c (fun v => by
    have h1 := hp v
    rw [sum_wt_graph G hw] at h1
    have h2 : ∑ j, c j ≤ ((m : ℝ) - 1) * δ - 1 + m := by
      have : ((∑ j, ⌊hL.eigenvalues₀ (i j)⌋ : ℤ) : ℝ) + 1 ≤ (((m : ℤ) - 1) * δ : ℤ) := by
        exact_mod_cast hcon
      simp only [c, Int.cast_add, sum_add_distrib, Int.cast_one, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast at this ⊢
      linarith
    have h3 : (δ : ℝ) ≤ G.degree v := by exact_mod_cast hδ v
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    obtain ⟨z, hz⟩ := pw_int G hw p (p v) v
    have h4 : pw (wt (G.lapMatrix ℝ) fun _ => 1) p (p v) v - (G.degree v - c (p v)) ≤ 0 := by
      refine int_le (z := z - (G.degree v - (⌊hL.eigenvalues₀ (i (p v))⌋ + 1)))
        (by rw [hz]; push_cast [c]; ring) ?_
      by_contra h5
      push Not at h5
      have h6 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ m - 1)
      nlinarith
    rw [hdiag]
    linarith) i hi
  have := Int.lt_floor_add_one (hL.eigenvalues₀ (i j))
  have h5 : hL.eigenvalues₀ (i j) < c j := by simp only [c]; push_cast; linarith
  linarith

/-! ### Laplacian and adjacency matrix -/

/-- Favaron's set for weights: `c`-dependent and `c`-dominating -/
lemma exists_dep_dom {b : V → V → ℝ} (hb : ∀ u v, b u v = b v u) (h0 : ∀ v, b v v = 0) (c : ℝ) :
    ∃ W : Finset V, (∀ v ∈ W, ∑ w ∈ W, b v w ≤ c) ∧ ∀ v ∉ W, c ≤ ∑ w ∈ W, b v w := by
  let F : Finset V → ℝ := fun W => ∑ v ∈ W, ∑ w ∈ W, b v w - 2 * c * #W
  have ins : ∀ (W : Finset V) (v : V), v ∉ W →
      F (insert v W) = F W + 2 * (∑ w ∈ W, b v w - c) := by
    intro W v hv
    have h1 : ∑ x ∈ W, ∑ w ∈ insert v W, b x w = ∑ w ∈ W, b v w + ∑ x ∈ W, ∑ w ∈ W, b x w := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by rw [sum_insert hv, hb x v]
    simp only [F]
    rw [sum_insert hv, h1, sum_insert hv, h0, card_insert_of_notMem hv]
    push_cast; ring
  obtain ⟨W, hW⟩ := Finite.exists_min F
  refine ⟨W, fun v hv => ?_, fun v hv => ?_⟩
  · have h1 := ins (W.erase v) v (notMem_erase v W)
    rw [insert_erase hv] at h1
    have h2 := hW (W.erase v)
    rw [← add_sum_erase _ _ hv, h0]
    linarith
  · have h1 := ins W v hv
    have h2 := hW (insert v W)
    linarith

/-- the comparison for a given set `W` -/
lemma compare {M L : Matrix V V ℝ} (hM : M.IsHermitian) (hL : L.IsHermitian) (W : Finset V)
    {c c' : ℝ} (hd : ∀ v, M v v = 0) (h1 : ∀ v ∈ W, ∑ w ∈ W, wt M (fun _ => 1) v w ≤ c)
    (h2 : ∀ v ∉ W, ∑ w ∈ Wᶜ, wt L (fun _ => 1) v w ≤ L v v - c') (k : Fin (Fintype.card V))
    (hk : c < hM.eigenvalues₀ k) : c' ≤ hL.eigenvalues₀ k := by
  let p : V → Fin 2 := fun v => if v ∈ W then 0 else 1
  have p0 : ∀ v, p v = 0 ↔ v ∈ W := fun v => by simp [p]
  have p1 : ∀ v, p v = 1 ↔ v ∉ W := fun v => by simp [p]
  have e0 : ∀ (b : V → V → ℝ) v, pw b p 0 v = ∑ w ∈ W, b v w := fun b v => by
    simp only [pw, p0]; rw [sum_ite_mem, univ_inter]
  have e1 : ∀ (b : V → V → ℝ) v, pw b p 1 v = ∑ w ∈ Wᶜ, b v w := fun b v => by
    simp only [pw, p1, ← mem_compl]; rw [sum_ite_mem, univ_inter]
  have f0 := finrank_Wj p 0
  have f1 := finrank_Wj p 1
  have c0 : #{v | p v = 0} = #W := by congr 1; ext v; simp [p0]
  have c1 : #{v | p v = 1} = Fintype.card V - #W := by
    rw [← card_compl]; congr 1; ext v; simp [p1]
  rw [c0] at f0; rw [c1] at f1
  have hWk : #W + k < Fintype.card V := by
    by_contra h
    refine absurd (eigenvalue_le hM k (Wj p 0) c (by omega) fun x hx => ?_) (not_le.2 hk)
    refine block_quad hM (s := fun _ => 1) (fun _ => one_pos) (fun v hv => ?_) hx
    rw [e0, hd]; have := h1 v ((p0 v).1 hv); linarith
  refine le_eigenvalue hL k (Wj p 1) c' (by omega) fun x hx => ?_
  have hN : (-L).IsHermitian := hL.neg
  have hw : wt (-L) (fun _ => 1) = wt L fun _ => 1 := by funext u v; simp [wt]
  have := block_quad (c := -c') hN (s := fun _ => 1) (fun _ => one_pos) (fun v hv => by
    rw [hw, e1, neg_apply]; have := h2 v ((p1 v).1 hv); linarith) hx
  rw [neg_mulVec, dotProduct_neg] at this
  linarith

/-- **Theorem 6**, weights: if `M` has zero diagonal and `L v v` is the absolute row sum of `M`, with
`|L u v| = |M u v|` for `u ≠ v`, then `λ_k(L) ≥ λ_k(M)`. -/
theorem lap_ge {M L : Matrix V V ℝ} (hM : M.IsHermitian) (hL : L.IsHermitian) (hd : ∀ v, M v v = 0)
    (ho : ∀ u v, u ≠ v → |L u v| = |M u v|) (hdL : ∀ v, L v v = ∑ w, |M v w|)
    (k : Fin (Fintype.card V)) : hM.eigenvalues₀ k ≤ hL.eigenvalues₀ k := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨c', h1, h2⟩ := exists_between hc
  refine h1.trans_le ?_
  obtain ⟨W, hW, hW'⟩ := exists_dep_dom (wt_symm hM fun _ => 1) (wt_self M _) c'
  have hw : wt L (fun _ => 1) = wt M fun _ => 1 := by
    funext u v; unfold wt; split_ifs with h
    · rfl
    · rw [ho u v h]
  refine compare hM hL W hd hW (fun v hv => ?_) k h2
  have h3 : ∑ w, |M v w| = ∑ w, wt M (fun _ => 1) v w := sum_congr rfl fun w _ => by
    unfold wt; split_ifs with h
    · subst h; simp [hd]
    · simp
  have h4 := sum_add_sum_compl W (fun w => wt M (fun _ => 1) v w)
  have := hW' v hv
  rw [hw, hdL, h3]; linarith

/-- **Theorem 6**, graphs: `μ_k ≥ ⌈λ_k⌉` for every graph and every `k`. -/
theorem lap_ge_ceil (hA : (G.adjMatrix ℝ).IsHermitian) (hL : (G.lapMatrix ℝ).IsHermitian)
    (k : Fin (Fintype.card V)) : (⌈hA.eigenvalues₀ k⌉ : ℝ) ≤ hL.eigenvalues₀ k := by
  have hwA : ∀ u v, wt (G.adjMatrix ℝ) (fun _ => 1) u v = a G u v := fun u v => by
    unfold wt a; rw [SimpleGraph.adjMatrix_apply]
    by_cases h : u = v
    · subst h; simp
    · by_cases h' : G.Adj u v <;> simp [h, h']
  have hwL : ∀ u v, wt (G.lapMatrix ℝ) (fun _ => 1) u v = a G u v := fun u v => by
    unfold wt a
    by_cases h : u = v
    · subst h; simp
    · by_cases h' : G.Adj u v <;>
        simp [h, h', SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
  have hdiag : ∀ v, G.lapMatrix ℝ v v = G.degree v := fun v => by
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  set z := ⌈hA.eigenvalues₀ k⌉ with hz
  obtain ⟨W, hW, hW'⟩ := exists_dep_dom (a_symm G) (fun v => by simp [a]) ((z : ℝ) - 1 / 2)
  have int : ∀ v, ∃ y : ℤ, ∑ w ∈ W, a G v w = y := fun v =>
    ⟨∑ w ∈ W, if G.Adj v w then 1 else 0, by push_cast; rfl⟩
  refine compare hA hL W (c := (z : ℝ) - 1) (fun v => by simp) (fun v hv => ?_) (fun v hv => ?_) k ?_
  · simp only [hwA]
    obtain ⟨y, hy⟩ := int v
    have h1 := hW v hv
    rw [hy] at h1 ⊢
    have : y < z := by
      have : (y : ℝ) < z := by linarith
      exact_mod_cast this
    have : (y : ℝ) + 1 ≤ z := by exact_mod_cast this
    linarith
  · simp only [hwL, hdiag]
    obtain ⟨y, hy⟩ := int v
    have h1 := hW' v hv
    have h4 := sum_add_sum_compl W (fun w => a G v w)
    rw [sum_a, hy] at h4
    rw [hy] at h1
    have : z < y + 1 := by
      have : (z : ℝ) < y + 1 := by linarith
      exact_mod_cast this
    have : (z : ℝ) ≤ y := by exact_mod_cast (by omega : z ≤ y)
    linarith
  · have := Int.ceil_lt_add_one (hA.eigenvalues₀ k)
    rw [← hz] at this; linarith

/-! ### Reversible Markov chains -/

/-- the reversible measure of the conductances `c` -/
def ms (c : V → V → ℝ) (v : V) : ℝ := ∑ w, c v w
/-- the symmetric matrix `√π_v P(v, w) / √π_w` of the chain `P(v, w) = c v w / π_v` -/
def chainM (c : V → V → ℝ) : Matrix V V ℝ := fun u v => c u v / (√(ms c u) * √(ms c v))

omit [DecidableEq V] in
lemma chainM_herm {c : V → V → ℝ} (hc : ∀ u v, c u v = c v u) : (chainM c).IsHermitian := by
  ext u v
  simp only [chainM, conjTranspose_apply, star_trivial]
  rw [hc, mul_comm]

lemma chainM_row {c : V → V → ℝ} (hc0 : ∀ u v, 0 ≤ c u v) (hπ : ∀ v, 0 < ms c v) (v : V) :
    ∑ w ∈ univ.erase v, |chainM c v w| * √(ms c w) = (1 - c v v / ms c v) * √(ms c v) := by
  have hv := Real.sqrt_pos.2 (hπ v)
  have h1 : ∀ w, |chainM c v w| * √(ms c w) = c v w / √(ms c v) := fun w => by
    have hw := Real.sqrt_pos.2 (hπ w)
    have h3 : |chainM c v w| = c v w / (√(ms c v) * √(ms c w)) :=
      abs_of_nonneg (div_nonneg (hc0 v w) (mul_pos hv hw).le)
    rw [h3]
    field_simp
  have h2 : ∑ w ∈ univ.erase v, c v w = ms c v - c v v := by
    rw [ms, ← add_sum_erase _ _ (mem_univ v)]; ring
  simp only [h1]
  rw [← sum_div, h2, div_eq_iff hv.ne', mul_assoc, Real.mul_self_sqrt (hπ v).le]
  have := (hπ v).ne'
  field_simp

/-- **Corollary 5.** Let `θ` be the eigenvalues of a reversible Markov chain, given by conductances `c`,
whose holding probabilities `c v v / π_v` are between `h` and `H`. Then `θ_k + θ_{n+1-k}` is between
`3 h - 1` and `1 + H`. -/
theorem chain_pair_sum {c : V → V → ℝ} (hc : ∀ u v, c u v = c v u) (hc0 : ∀ u v, 0 ≤ c u v)
    (hπ : ∀ v, 0 < ms c v) {h H : ℝ} (hh : ∀ v, h ≤ c v v / ms c v) (hH : ∀ v, c v v / ms c v ≤ H)
    (k : Fin (Fintype.card V)) :
    3 * h - 1 ≤ (chainM_herm hc).eigenvalues₀ k + (chainM_herm hc).eigenvalues₀ k.rev ∧
      (chainM_herm hc).eigenvalues₀ k + (chainM_herm hc).eigenvalues₀ k.rev ≤ 1 + H := by
  have hk := k.2
  have hs : ∀ v, 0 < √(ms c v) := fun v => Real.sqrt_pos.2 (hπ v)
  have hd : ∀ v, chainM c v v = c v v / ms c v := fun v => by
    rw [chainM, Real.mul_self_sqrt (hπ v).le]
  have e : ∑ j, (chainM_herm hc).eigenvalues₀ (![k, k.rev] j)
      = (chainM_herm hc).eigenvalues₀ k + (chainM_herm hc).eigenvalues₀ k.rev := by
    simp [Fin.sum_univ_two]
  rw [← e]
  constructor
  · refine le_sum_eig (chainM_herm hc) hs two_pos (fun v => ?_) _ ?_
    · rw [chainM_row hc0 hπ, hd]
      have := mul_le_mul_of_nonneg_right (hh v) (hs v).le
      push_cast; nlinarith
    · simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, Fin.val_rev]; omega
  · refine sum_eig_le (chainM_herm hc) hs (fun v => ?_) _ ?_
    · rw [chainM_row hc0 hπ, hd]
      have := mul_le_mul_of_nonneg_right (hH v) (hs v).le
      push_cast; nlinarith
    · rw [show Fintype.card V * (2 - 1) = Fintype.card V by simp]
      simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, Fin.val_rev]; omega

end EigenvaluePairs

#print axioms EigenvaluePairs.sum_eig_le
#print axioms EigenvaluePairs.le_sum_eig
#print axioms EigenvaluePairs.sum_eig_le_radius
#print axioms EigenvaluePairs.radius_le_sum_eig
#print axioms EigenvaluePairs.graph_pair
#print axioms EigenvaluePairs.graph_ceil
#print axioms EigenvaluePairs.lap_floor
#print axioms EigenvaluePairs.chain_pair_sum
#print axioms EigenvaluePairs.lap_ge
#print axioms EigenvaluePairs.lap_ge_ceil
