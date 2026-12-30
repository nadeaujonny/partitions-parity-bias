import EigenvaluePairs

open Finset Matrix

noncomputable section

/-!
# Pairs of eigenvalues of a reversible Markov chain without holding

A reversible chain is given by its conductances `c v w = π v * P v w`, a symmetric nonnegative
function with `c v v = 0`; `π v` is the sum `mass c v` of the row of `v`. The matrix `chain c` with
the entries `c v w / √(π v π w)` is symmetric and similar to `P`. The number `p₀` is a lower bound for
the positive transition probabilities: `p₀ * π v ≤ c v w` whenever `c v w ≠ 0`.

`chain_pair` (Theorem 2 of the note on the random walk): if the `i`-th largest eigenvalue is larger
than `1 - p₀`, then its sum with the `i`-th smallest one is at most `1 - p₀`.

The proof and the code were written with Claude (Anthropic).
-/

namespace EigenvaluePairs

variable {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ)

/-- the reversible measure -/
def mass (v : V) : ℝ := ∑ w, c v w
/-- the symmetric matrix of the chain -/
def chain : Matrix V V ℝ := fun u v => c u v / (√(mass c u) * √(mass c v))
/-- the form of the conductances -/
def cB (x y : V → ℝ) : ℝ := ∑ v, ∑ w, c v w * (x v * y w)
/-- the energy -/
def cQ (x : V → ℝ) : ℝ := (∑ v, ∑ w, c v w * (x v - x w) ^ 2) / 2
/-- the function `x / √π` -/
def cu (x : V → ℝ) : V → ℝ := fun v => x v / √(mass c v)
/-- the sums of `c s w * x w` over `w` outside of `S`, for `s ∈ S` -/
def cr (S : Finset V) (x : V → ℝ) (v : V) : ℝ := if v ∈ S then ∑ w, c v w * pT S x w else 0

variable {c}

omit [DecidableEq V] in
lemma chain_herm (hc : ∀ u v, c u v = c v u) : (chain c).IsHermitian := by
  ext u v
  simp only [chain, conjTranspose_apply, star_trivial]
  rw [hc, mul_comm]

omit [DecidableEq V] in
lemma chain_quad (x : V → ℝ) : x ⬝ᵥ chain c *ᵥ x = cB c (cu c x) (cu c x) := by
  simp only [cB, dotProduct, mulVec, mul_sum, chain, cu]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by
    rw [div_mul_div_comm, div_mul_eq_mul_div, mul_div_assoc', mul_div_assoc']; ring_nf

omit [DecidableEq V] in
lemma cu_norm (hπ : ∀ v, 0 < mass c v) (x : V → ℝ) :
    x ⬝ᵥ x = ∑ v, mass c v * cu c x v ^ 2 := by
  refine sum_congr rfl fun v _ => ?_
  have := (hπ v).ne'
  rw [cu, div_pow, Real.sq_sqrt (hπ v).le]; field_simp

omit [DecidableEq V] in
lemma cQ_eq (hc : ∀ u v, c u v = c v u) (x : V → ℝ) :
    cQ c x = ∑ v, mass c v * x v ^ 2 - cB c x x := by
  have h1 : ∑ v, ∑ w, c v w * x v ^ 2 = ∑ v, mass c v * x v ^ 2 :=
    sum_congr rfl fun v _ => by rw [← sum_mul, mass]
  have h2 : ∑ v, ∑ w, c v w * x w ^ 2 = ∑ v, mass c v * x v ^ 2 := by
    rw [sum_comm, ← h1]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [hc]
  have : ∑ v, ∑ w, c v w * (x v - x w) ^ 2 = ∑ v, ∑ w, c v w * x v ^ 2
      + ∑ v, ∑ w, c v w * x w ^ 2 - 2 * cB c x x := by
    simp only [cB, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
  rw [cQ, this, h1, h2]; ring

omit [DecidableEq V] in
lemma cB_add (hc : ∀ u v, c u v = c v u) (x y : V → ℝ) :
    cB c (x + y) (x + y) = cB c x x + 2 * cB c x y + cB c y y := by
  have h : cB c y x = cB c x y := by
    unfold cB; rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [hc]; ring
  have : cB c (x + y) (x + y) = cB c x x + cB c x y + cB c y x + cB c y y := by
    simp only [cB, ← sum_add_distrib, Pi.add_apply]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
  rw [this, h]; ring

/-- a maximal set of states without transitions inside -/
lemma exists_free (hc : ∀ u v, c u v = c v u) (h0 : ∀ v, c v v = 0) :
    ∃ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, c u v = 0) ∧ ∀ w ∉ S, ∃ s ∈ S, c w s ≠ 0 := by
  classical
  let G : SimpleGraph V :=
    { Adj := fun u v => c u v ≠ 0
      symm := ⟨fun u v h => by rwa [hc] at h⟩
      loopless := ⟨fun v h => h (h0 v)⟩ }
  obtain ⟨S, h1, h2⟩ := exists_indep G
  exact ⟨S, fun u hu v hv => not_not.1 (h1 u hu v hv), h2⟩

lemma cB_zero {S : Finset V} (hS : ∀ u ∈ S, ∀ v ∈ S, c u v = 0) (x y : V → ℝ)
    (hx : ∀ v ∉ S, x v = 0) (hy : ∀ v ∉ S, y v = 0) : cB c x y = 0 := by
  refine sum_eq_zero fun v _ => sum_eq_zero fun w _ => ?_
  by_cases hv : v ∈ S
  · by_cases hw : w ∈ S
    · simp [hS v hv w hw]
    · simp [hy w hw]
  · simp [hx v hv]

/-- the energy of a function that vanishes on `S` -/
lemma cQ_pT (hc : ∀ u v, c u v = c v u) (hc0 : ∀ u v, 0 ≤ c u v) {p₀ : ℝ}
    (hp : ∀ v w, c v w ≠ 0 → p₀ * mass c v ≤ c v w) {S : Finset V}
    (hD : ∀ w ∉ S, ∃ s ∈ S, c w s ≠ 0) (x : V → ℝ) :
    p₀ * ∑ w, mass c w * pT S x w ^ 2 ≤ cQ c (pT S x) := by
  set q := pT S x with hq
  have q0 : ∀ v ∈ S, q v = 0 := fun v hv => by simp [hq, pT, hv]
  have key : ∀ w, p₀ * (mass c w * q w ^ 2) ≤ ∑ s ∈ S, c w s * q w ^ 2 := by
    intro w
    by_cases hw : w ∈ S
    · simp [q0 w hw]
    · obtain ⟨s, hs, h⟩ := hD w hw
      calc p₀ * (mass c w * q w ^ 2) = p₀ * mass c w * q w ^ 2 := by ring
        _ ≤ c w s * q w ^ 2 := mul_le_mul_of_nonneg_right (hp w s h) (sq_nonneg _)
        _ ≤ _ := single_le_sum (f := fun s => c w s * q w ^ 2)
            (fun s _ => mul_nonneg (hc0 w s) (sq_nonneg _)) hs
  have h1 : p₀ * ∑ w, mass c w * q w ^ 2 ≤ ∑ v ∈ S, ∑ w, c v w * (q v - q w) ^ 2 := by
    calc _ = ∑ w, p₀ * (mass c w * q w ^ 2) := mul_sum _ _ _
      _ ≤ ∑ w, ∑ s ∈ S, c w s * q w ^ 2 := sum_le_sum fun w _ => key w
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun v hv => sum_congr rfl fun w _ => by rw [q0 v hv, hc]; ring
  have h2 : p₀ * ∑ w, mass c w * q w ^ 2 ≤ ∑ v ∈ Sᶜ, ∑ w, c v w * (q v - q w) ^ 2 := by
    calc _ = ∑ w, p₀ * (mass c w * q w ^ 2) := mul_sum _ _ _
      _ = ∑ w ∈ Sᶜ, p₀ * (mass c w * q w ^ 2) := by
          symm; refine sum_subset (subset_univ _) fun w _ hw => ?_
          rw [q0 w (by simpa using hw)]; ring
      _ ≤ ∑ w ∈ Sᶜ, ∑ s ∈ S, c w s * q w ^ 2 := sum_le_sum fun w _ => key w
      _ ≤ _ := by
        refine sum_le_sum fun w _ => ?_
        calc ∑ s ∈ S, c w s * q w ^ 2 = ∑ s ∈ S, c w s * (q w - q s) ^ 2 :=
              sum_congr rfl fun s hs => by rw [q0 s hs, sub_zero]
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
              fun s _ _ => mul_nonneg (hc0 w s) (sq_nonneg _)
  have h3 := sum_add_sum_compl S (fun v => ∑ w, c v w * (q v - q w) ^ 2)
  unfold cQ
  linarith

variable (c) in
/-- the new function: `r / (η π)` on `S`, `-u` outside -/
def cy (S : Finset V) (η : ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x := (fun v => (η * mass c v)⁻¹ * cr c S x v) + (-1 : ℝ) • pT S x
  map_add' x y := by
    funext v
    have : (∑ w, c v w * if w ∈ S then 0 else x w + y w)
        = (∑ w, c v w * if w ∈ S then 0 else x w) + ∑ w, c v w * if w ∈ S then 0 else y w := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun w _ => by split_ifs <;> ring
    simp only [cr, pT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]
    split_ifs <;> ring
  map_smul' k x := by
    funext v
    have : (∑ w, c v w * if w ∈ S then 0 else k * x w)
        = k * ∑ w, c v w * if w ∈ S then 0 else x w := by
      rw [mul_sum]; exact sum_congr rfl fun w _ => by split_ifs <;> ring
    simp only [cr, pT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, this]
    split_ifs <;> ring

lemma cy_apply (S : Finset V) (η : ℝ) (x : V → ℝ) :
    cy c S η x = (fun v => (η * mass c v)⁻¹ * cr c S x v) + (-1 : ℝ) • pT S x := rfl

/-- the main estimate -/
lemma chain_ineq (hc : ∀ u v, c u v = c v u) (hc0 : ∀ u v, 0 ≤ c u v) (hπ : ∀ v, 0 < mass c v)
    {p₀ θ η : ℝ} (hp : ∀ v w, c v w ≠ 0 → p₀ * mass c v ≤ c v w) {S : Finset V}
    (hS : ∀ u ∈ S, ∀ v ∈ S, c u v = 0) (hD : ∀ w ∉ S, ∃ s ∈ S, c w s ≠ 0)
    (hη : η = θ - (1 - p₀)) (η0 : 0 < η) (θ0 : 0 < θ) (u : V → ℝ)
    (hu : θ * ∑ v, mass c v * u v ^ 2 ≤ cB c u u) :
    cB c (cy c S η u) (cy c S η u) ≤ -η * ∑ v, mass c v * cy c S η u v ^ 2 := by
  set q := pT S u with hq
  set p := pS S u with hpdef
  set r := cr c S u with hr
  set z : V → ℝ := fun v => (η * mass c v)⁻¹ * r v with hz
  have p0 : ∀ v ∉ S, p v = 0 := fun v hv => by simp [hpdef, pS, hv]
  have r0 : ∀ v ∉ S, r v = 0 := fun v hv => by simp [hr, cr, hv]
  have z0 : ∀ v ∉ S, z v = 0 := fun v hv => by simp [hz, r0 v hv]
  have q0 : ∀ v ∈ S, q v = 0 := fun v hv => by simp [hq, pT, hv]
  set E := ∑ v, mass c v * q v ^ 2 with hE
  set K := cQ c q with hK
  set R := ∑ v, r v ^ 2 / mass c v with hR
  have hBq : cB c q q = E - K := by rw [hK, cQ_eq hc]; ring
  have hKE : p₀ * E ≤ K := cQ_pT hc hc0 hp hD u
  have norm_add : ∀ y : V → ℝ, (∀ v ∉ S, y v = 0) → ∀ k : ℝ,
      ∑ v, mass c v * (y + k • q) v ^ 2 = ∑ v, mass c v * y v ^ 2 + k ^ 2 * E := by
    intro y hy k
    rw [hE, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S
    · simp [q0 v hv]
    · simp [hy v hv]; ring
  have cross : ∀ y : V → ℝ, (∀ v ∉ S, y v = 0) → cB c y q = ∑ v, y v * r v := by
    intro y hy
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S
    · simp only [hr, cr, hv, if_true, mul_sum]
      exact sum_congr rfl fun w _ => by ring
    · simp [hy v hv]
  have Bs : ∀ y : V → ℝ, (∀ v ∉ S, y v = 0) → ∀ k : ℝ,
      cB c (y + k • q) (y + k • q) = 2 * k * ∑ v, y v * r v + k ^ 2 * cB c q q := by
    intro y hy k
    have h2 : cB c y (k • q) = k * ∑ v, y v * r v := by
      rw [← cross y hy, cB, cB, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun w _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have h3 : cB c (k • q) (k • q) = k ^ 2 * cB c q q := by
      simp only [cB, mul_sum, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
    rw [cB_add hc, cB_zero hS y y hy hy, h2, h3]; ring
  have hus : u = p + (1 : ℝ) • q := by rw [one_smul]; exact split u
  have sq : 2 * θ * ∑ v, p v * r v ≤ θ ^ 2 * ∑ v, mass c v * p v ^ 2 + R := by
    rw [mul_sum, mul_sum, hR, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have h1 : 0 ≤ (θ * mass c v * p v - r v) ^ 2 / mass c v := div_nonneg (sq_nonneg _) (hπ v).le
    have h2 : (θ * mass c v * p v - r v) ^ 2 / mass c v
        = θ ^ 2 * (mass c v * p v ^ 2) + r v ^ 2 / mass c v - 2 * θ * (p v * r v) := by
      have := (hπ v).ne'
      field_simp; ring
    linarith
  have hR1 : θ * (K - (1 - θ) * E) ≤ R := by
    have h1 : θ * (∑ v, mass c v * p v ^ 2 + E) ≤ 2 * ∑ v, p v * r v + (E - K) := by
      have e1 := norm_add p p0 1
      have e2 := Bs p p0 1
      rw [← hus] at e1 e2
      rw [e1, e2, hBq] at hu
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 θ0.le]
  have e1 : ∑ v, z v * r v = η⁻¹ * R := by
    rw [hR, mul_sum]
    exact sum_congr rfl fun v _ => by simp only [hz, mul_inv]; ring
  have e2 : ∑ v, mass c v * z v ^ 2 = η⁻¹ ^ 2 * R := by
    rw [hR, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have := (hπ v).ne'
    simp only [hz, mul_inv]; field_simp
  rw [cy_apply, norm_add z z0, Bs z z0, e1, e2, hBq]
  have hi : η * η⁻¹ = 1 := mul_inv_cancel₀ η0.ne'
  have i0 : 0 < η⁻¹ := inv_pos.2 η0
  have key : 0 ≤ R + η * K - η * (1 + η) * E := by
    have h1 : (θ + η) * (p₀ * E) ≤ (θ + η) * K := mul_le_mul_of_nonneg_left hKE (by linarith)
    have h3 : (θ + η) * (p₀ * E) = θ * (1 - θ) * E + η * (1 + η) * E := by
      have : p₀ = η + 1 - θ := by rw [hη]; ring
      rw [this]; ring
    nlinarith
  have k2 : 0 ≤ η⁻¹ * (R + η * K - η * (1 + η) * E) := mul_nonneg i0.le key
  have k3 : η⁻¹ * (R + η * K - η * (1 + η) * E) = η⁻¹ * R + K - (1 + η) * E := by
    linear_combination (K - (1 + η) * E) * hi
  have k4 : η * (η⁻¹ ^ 2 * R) = η⁻¹ * R := by linear_combination η⁻¹ * R * hi
  rw [k3] at k2
  nlinarith

/-- **Theorem 2.** Let `c` be the conductances of a reversible Markov chain without holding, and `p₀` a
lower bound for its positive transition probabilities. If the `i`-th largest eigenvalue is larger than
`1 - p₀`, then its sum with the `i`-th smallest one is at most `1 - p₀`. -/
theorem chain_pair (hc : ∀ u v, c u v = c v u) (hc0 : ∀ u v, 0 ≤ c u v) (hd : ∀ v, c v v = 0)
    (hπ : ∀ v, 0 < mass c v) {p₀ : ℝ} (hp : ∀ v w, c v w ≠ 0 → p₀ * mass c v ≤ c v w)
    (i : Fin (Fintype.card V)) (hi : 1 - p₀ < (chain_herm hc).eigenvalues₀ i) :
    (chain_herm hc).eigenvalues₀ i + (chain_herm hc).eigenvalues₀ i.rev ≤ 1 - p₀ := by
  set hN := chain_herm hc
  set θ := hN.eigenvalues₀ i with hθ
  have s0 : ∀ v, 0 < √(mass c v) := fun v => Real.sqrt_pos.2 (hπ v)
  -- `p₀ ≤ 1`
  have hp1 : p₀ ≤ 1 := by
    have v : V := idx i
    obtain ⟨w, hw⟩ : ∃ w, c v w ≠ 0 := by
      by_contra h
      push Not at h
      have := hπ v
      simp [mass, h] at this
    have h1 := hp v w hw
    have h2 : c v w ≤ mass c v := single_le_sum (f := fun w => c v w) (fun w _ => hc0 v w) (mem_univ w)
    by_contra h
    push Not at h
    nlinarith [hπ v]
  have θ0 : 0 < θ := by linarith
  set η := θ - (1 - p₀) with hη
  have η0 : 0 < η := by linarith
  obtain ⟨S, hS, hD⟩ := exists_free hc hd
  obtain ⟨U, hU, hUq⟩ := exists_high hN i
  let uL : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := cu c
      map_add' := fun x y => by funext v; simp only [cu, Pi.add_apply]; ring
      map_smul' := fun k x => by
        funext v; simp only [cu, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let sL : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun x v => √(mass c v) * x v
      map_add' := fun x y => by funext v; simp only [Pi.add_apply]; ring
      map_smul' := fun k x => by
        funext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have us : ∀ x, cu c (sL x) = x := fun x => by
    funext v; simp only [cu, sL, LinearMap.coe_mk, AddHom.coe_mk]
    have := (s0 v).ne'
    field_simp
  let F := sL ∘ₗ cy c S η ∘ₗ uL
  have hF : ∀ x, cu c (F x) = cy c S η (cu c x) := fun x => us _
  have hUq' : ∀ x ∈ U, θ * ∑ v, mass c v * cu c x v ^ 2 ≤ cB c (cu c x) (cu c x) :=
    fun x hx => by rw [← chain_quad, ← cu_norm hπ]; exact hUq x hx
  have inj : Function.Injective (F.domRestrict U) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine Subtype.ext ?_
    have h1 : cy c S η (cu c x) = 0 := by
      rw [← hF]
      have : F x = 0 := hx
      rw [this]; funext v; simp [cu]
    have hz : ∀ v ∉ S, cu c (x : V → ℝ) v = 0 := by
      intro v hv
      have h2 := congrFun h1 v
      rw [cy_apply] at h2
      simpa [cr, pT, hv] using h2
    have h2 := hUq' x x.2
    rw [cB_zero hS _ _ hz hz, ← cu_norm hπ] at h2
    have h3 : 0 ≤ (x : V → ℝ) ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg _
    have h4 : (x : V → ℝ) ⬝ᵥ x = 0 := by nlinarith
    exact dotProduct_self_eq_zero.1 h4
  have := eigenvalue_le hN i.rev (LinearMap.range (F.domRestrict U)) (-η)
    (by rw [LinearMap.finrank_range_of_inj inj, hU, Fin.val_rev]; have := i.2; omega) (by
      rintro _ ⟨x, rfl⟩
      rw [chain_quad, cu_norm hπ, LinearMap.domRestrict_apply, hF]
      exact chain_ineq hc hc0 hπ hp hS hD hη η0 θ0 _ (hUq' x x.2))
  linarith

end EigenvaluePairs

#print axioms EigenvaluePairs.chain_pair
