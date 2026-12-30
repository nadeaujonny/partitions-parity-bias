import EigenvaluePairs

open Finset Matrix

noncomputable section

/-!
# Pairs of eigenvalues of the random walk on a graph

`walk G` is the symmetric matrix `D^(-1/2) A D^(-1/2)`, which has the eigenvalues of the transition
matrix `D^(-1) A` of the simple random walk. As in `EigenvaluePairs.lean`, `eigenvalues₀ i` is the
`i`-th largest eigenvalue (from `0`), and `i.rev` is the index of the `i`-th smallest one.

* `walk_pair` (Theorem 1): if `θ i > 1 - 1 / Δ`, then `θ i + θ i.rev ≤ 1 - 1 / Δ`.
* `walk_pair_all` (Theorem 2): the same for every `i`, if every degree is at least `6`.

The proof and the code were written with Claude (Anthropic).
-/

namespace EigenvaluePairs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- the symmetric matrix of the random walk -/
def walk : Matrix V V ℝ := fun u v => a G u v / (√(G.degree u) * √(G.degree v))

omit [DecidableEq V] in
lemma walk_herm : (walk G).IsHermitian := by
  ext u v
  simp only [walk, conjTranspose_apply, star_trivial]
  rw [a_symm, mul_comm]

variable {G}

/-- the function `x / √d` -/
def un (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) : V → ℝ :=
  fun v => x v / √(G.degree v)

omit [DecidableEq V] in
lemma walk_quad (x : V → ℝ) : x ⬝ᵥ walk G *ᵥ x = B G (un G x) (un G x) := by
  simp only [B, dotProduct, mulVec, mul_sum, walk, un]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by
    rw [div_mul_div_comm, div_mul_eq_mul_div, mul_div_assoc', mul_div_assoc']; ring_nf

omit [DecidableEq V] in
lemma un_norm (hd : ∀ v, 1 ≤ G.degree v) (x : V → ℝ) :
    x ⬝ᵥ x = ∑ v, (G.degree v : ℝ) * un G x v ^ 2 := by
  refine sum_congr rfl fun v _ => ?_
  have h : (0 : ℝ) < G.degree v := by exact_mod_cast hd v
  rw [un, div_pow, Real.sq_sqrt h.le]; field_simp

variable (G) in
/-- the new vector: `r / (η d)` on `S`, `-u` outside -/
def yw (S : Finset V) (η : ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x := (fun v => (η * G.degree v)⁻¹ * rr G S x v) + (-1 : ℝ) • pT S x
  map_add' x y := by
    funext v
    have : (∑ w, a G v w * if w ∈ S then 0 else x w + y w)
        = (∑ w, a G v w * if w ∈ S then 0 else x w) + ∑ w, a G v w * if w ∈ S then 0 else y w := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun w _ => by split_ifs <;> ring
    simp only [rr, pT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]
    split_ifs <;> ring
  map_smul' c x := by
    funext v
    have : (∑ w, a G v w * if w ∈ S then 0 else c * x w)
        = c * ∑ w, a G v w * if w ∈ S then 0 else x w := by
      rw [mul_sum]; exact sum_congr rfl fun w _ => by split_ifs <;> ring
    simp only [rr, pT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, this]
    split_ifs <;> ring

lemma yw_apply (S : Finset V) (η : ℝ) (x : V → ℝ) :
    yw G S η x = (fun v => (η * G.degree v)⁻¹ * rr G S x v) + (-1 : ℝ) • pT S x := rfl

/-- the main estimate for the random walk -/
lemma walk_ineq {S : Finset V} (hS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (hD : ∀ w ∉ S, ∃ s ∈ S, G.Adj w s) {Δ θ η : ℝ} (hd : ∀ v, 1 ≤ G.degree v)
    (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ) (hΔ1 : 1 ≤ Δ) (hη : η = θ - (1 - 1 / Δ)) (η0 : 0 < η)
    (θ1 : θ ≤ 1) (u : V → ℝ)
    (hu : θ * ∑ v, (G.degree v : ℝ) * u v ^ 2 ≤ B G u u) :
    B G (yw G S η u) (yw G S η u) ≤ -η * ∑ v, (G.degree v : ℝ) * yw G S η u v ^ 2 := by
  have d0 : ∀ v, (0 : ℝ) < G.degree v := fun v => by exact_mod_cast hd v
  have Δ0 : 0 < Δ := by linarith
  have hinv : 1 / Δ ≤ 1 := by rw [div_le_one Δ0]; exact hΔ1
  have θ0 : 0 < θ := by linarith
  set q := pT S u with hq
  set p := pS S u with hp
  set r := rr G S u with hr
  set z : V → ℝ := fun v => (η * G.degree v)⁻¹ * r v with hz
  have p0 : ∀ v ∉ S, p v = 0 := fun v hv => by simp [hp, pS, hv]
  have r0 : ∀ v ∉ S, r v = 0 := fun v hv => by simp [hr, rr, hv]
  have z0 : ∀ v ∉ S, z v = 0 := fun v hv => by simp [hz, r0 v hv]
  have q0 : ∀ v ∈ S, q v = 0 := fun v hv => by simp [hq, pT, hv]
  set N := ∑ v, q v ^ 2 with hN
  set E := ∑ v, (G.degree v : ℝ) * q v ^ 2 with hE
  set K := Q G q with hK
  set R := ∑ v, r v ^ 2 / G.degree v with hR
  have hBq : B G q q = E - K := by rw [hK, Q_eq]; ring
  have hKN : N ≤ K := Q_pT (G := G) (S := S) hD u
  have hEN : E ≤ Δ * N := by
    rw [hE, hN, mul_sum]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hΔ v) (sq_nonneg _)
  have N0 : 0 ≤ N := sum_nonneg fun v _ => sq_nonneg _
  have norm_add : ∀ y : V → ℝ, (∀ v ∉ S, y v = 0) → ∀ c : ℝ,
      ∑ v, (G.degree v : ℝ) * (y + c • q) v ^ 2
        = ∑ v, (G.degree v : ℝ) * y v ^ 2 + c ^ 2 * E := by
    intro y hy c
    rw [hE, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S
    · simp [q0 v hv]
    · simp [hy v hv]; ring
  have Bs : ∀ y : V → ℝ, (∀ v ∉ S, y v = 0) → ∀ c : ℝ,
      B G (y + c • q) (y + c • q) = 2 * c * ∑ v, y v * r v + c ^ 2 * B G q q := by
    intro y hy c
    have h2 : B G y (c • q) = c * ∑ v, y v * r v := by
      rw [← B_cross (G := G) (S := S) y u hy, B, B, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun w _ => by simp only [Pi.smul_apply, smul_eq_mul, hq]; ring
    have h3 : B G (c • q) (c • q) = c ^ 2 * B G q q := by
      simp only [B, mul_sum, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
    rw [B_add, B_zero hS y y hy hy, h2, h3]; ring
  have hus : u = p + (1 : ℝ) • q := by rw [one_smul]; exact split u
  have sq : 2 * θ * ∑ v, p v * r v ≤ θ ^ 2 * ∑ v, (G.degree v : ℝ) * p v ^ 2 + R := by
    rw [mul_sum, mul_sum, hR, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have h1 : 0 ≤ (θ * G.degree v * p v - r v) ^ 2 / G.degree v :=
      div_nonneg (sq_nonneg _) (d0 v).le
    have h2 : (θ * G.degree v * p v - r v) ^ 2 / G.degree v
        = θ ^ 2 * (G.degree v * p v ^ 2) + r v ^ 2 / G.degree v - 2 * θ * (p v * r v) := by
      have := (d0 v).ne'
      field_simp; ring
    linarith
  have hR1 : θ * (K - (1 - θ) * E) ≤ R := by
    have h1 : θ * (∑ v, (G.degree v : ℝ) * p v ^ 2 + E) ≤ 2 * ∑ v, p v * r v + (E - K) := by
      have e1 := norm_add p p0 1
      have e2 := Bs p p0 1
      rw [← hus] at e1 e2
      rw [e1, e2, hBq] at hu
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 θ0.le]
  have e1 : ∑ v, z v * r v = η⁻¹ * R := by
    rw [hR, mul_sum]
    exact sum_congr rfl fun v _ => by simp only [hz, mul_inv]; ring
  have e2 : ∑ v, (G.degree v : ℝ) * z v ^ 2 = η⁻¹ ^ 2 * R := by
    rw [hR, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have := (d0 v).ne'
    simp only [hz, mul_inv]; field_simp
  rw [yw_apply, norm_add z z0, Bs z z0, e1, e2, hBq]
  have hi : η * η⁻¹ = 1 := mul_inv_cancel₀ η0.ne'
  have i0 : 0 < η⁻¹ := inv_pos.2 η0
  -- it is enough to show `0 ≤ R + η K - η (1 + η) E`
  have key : 0 ≤ R + η * K - η * (1 + η) * E := by
    have c0 : 0 ≤ θ * (1 - θ) + η + η ^ 2 := by
      have : 0 ≤ θ * (1 - θ) := mul_nonneg θ0.le (by linarith)
      positivity
    have h1 : (θ + η) * N ≤ (θ + η) * K := mul_le_mul_of_nonneg_left hKN (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hEN c0
    have h3 : (θ * (1 - θ) + η + η ^ 2) * Δ = θ + η := by
      rw [hη]; field_simp; ring
    have h4 : (θ * (1 - θ) + η + η ^ 2) * (Δ * N) = (θ + η) * N := by rw [← mul_assoc, h3]
    nlinarith
  have k2 : 0 ≤ η⁻¹ * (R + η * K - η * (1 + η) * E) := mul_nonneg i0.le key
  have k3 : η⁻¹ * (R + η * K - η * (1 + η) * E) = η⁻¹ * R + K - (1 + η) * E := by
    linear_combination (K - (1 + η) * E) * hi
  have k4 : η * (η⁻¹ ^ 2 * R) = η⁻¹ * R := by linear_combination η⁻¹ * R * hi
  rw [k3] at k2
  nlinarith

variable (G) in
/-- **Theorem 1.** If the `i`-th largest eigenvalue of the random walk is larger than `1 - 1 / Δ`,
where `Δ` is a bound for the degrees, then its sum with the `i`-th smallest one is at most
`1 - 1 / Δ`. -/
theorem walk_pair {Δ : ℝ} (hd : ∀ v, 1 ≤ G.degree v) (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ)
    (i : Fin (Fintype.card V)) (hi : 1 - 1 / Δ < (walk_herm G).eigenvalues₀ i) :
    (walk_herm G).eigenvalues₀ i + (walk_herm G).eigenvalues₀ i.rev ≤ 1 - 1 / Δ := by
  set hN := walk_herm G
  set θ := hN.eigenvalues₀ i with hθ
  have d0 : ∀ v, (0 : ℝ) < G.degree v := fun v => by exact_mod_cast hd v
  have s0 : ∀ v, 0 < √(G.degree v : ℝ) := fun v => Real.sqrt_pos.2 (d0 v)
  have hΔ1 : 1 ≤ Δ := by
    have v : V := idx i
    have : (1 : ℝ) ≤ G.degree v := by exact_mod_cast hd v
    exact this.trans (hΔ v)
  have θ1 : θ ≤ 1 := by
    refine eigenvalue_le hN i ⊤ 1 (by rw [finrank_top, Module.finrank_fintype_fun_eq_card]; omega) ?_
    intro x _
    have h0 : 0 ≤ Q G (un G x) := by
      unfold Q
      exact div_nonneg (sum_nonneg fun v _ => sum_nonneg fun w _ =>
        mul_nonneg (a_nonneg G v w) (sq_nonneg _)) (by norm_num)
    rw [Q_eq] at h0
    rw [walk_quad, un_norm hd]; linarith
  set η := θ - (1 - 1 / Δ) with hη
  have η0 : 0 < η := by linarith
  obtain ⟨S, hS, hD⟩ := exists_indep G
  obtain ⟨U, hU, hUq⟩ := exists_high hN i
  -- the map in the coordinates of the matrix
  let uL : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := un G
      map_add' := fun x y => by funext v; simp only [un, Pi.add_apply]; ring
      map_smul' := fun c x => by
        funext v; simp only [un, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let sL : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun x v => √(G.degree v : ℝ) * x v
      map_add' := fun x y => by funext v; simp only [Pi.add_apply]; ring
      map_smul' := fun c x => by
        funext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have us : ∀ x, un G (sL x) = x := fun x => by
    funext v; simp only [un, sL, LinearMap.coe_mk, AddHom.coe_mk]
    have := (s0 v).ne'
    field_simp
  let F := sL ∘ₗ yw G S η ∘ₗ uL
  have hF : ∀ x, un G (F x) = yw G S η (un G x) := fun x => us _
  have hUq' : ∀ x ∈ U, θ * ∑ v, (G.degree v : ℝ) * un G x v ^ 2 ≤ B G (un G x) (un G x) :=
    fun x hx => by rw [← walk_quad, ← un_norm hd]; exact hUq x hx
  have inj : Function.Injective (F.domRestrict U) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine Subtype.ext ?_
    have h1 : yw G S η (un G x) = 0 := by
      rw [← hF]
      have : F x = 0 := hx
      rw [this]; funext v; simp [un]
    have hp : ∀ v ∉ S, un G (x : V → ℝ) v = 0 := by
      intro v hv
      have h2 := congrFun h1 v
      rw [yw_apply] at h2
      simpa [rr, pT, hv] using h2
    have h2 := hUq' x x.2
    rw [B_zero hS _ _ hp hp, ← un_norm hd] at h2
    have h3 : 0 ≤ (x : V → ℝ) ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg _
    have θ0 : 0 < θ := by
      have : 1 / Δ ≤ 1 := by rw [div_le_one (by linarith)]; exact hΔ1
      linarith
    have h4 : (x : V → ℝ) ⬝ᵥ x = 0 := by nlinarith
    exact dotProduct_self_eq_zero.1 h4
  have := eigenvalue_le hN i.rev (LinearMap.range (F.domRestrict U)) (-η)
    (by rw [LinearMap.finrank_range_of_inj inj, hU, Fin.val_rev]; have := i.2; omega) (by
      rintro _ ⟨x, rfl⟩
      rw [walk_quad, un_norm hd, LinearMap.domRestrict_apply, hF]
      exact walk_ineq hS hD hd hΔ hΔ1 hη η0 θ1 _ (hUq' x x.2))
  linarith

/-- the arithmetic at one vertex, third case of the proof -/
lemma vertex_arith {d t s : ℝ} (hd : 6 ≤ d) (s0 : 0 ≤ s) (hs : s ≤ 1 / 10)
    (ht : 1 - 1 / d - s ≤ t) :
    1 / d ≤ 1.865 * t ^ 2 * (1 / (d + 1)) + 1.366 * (t * s) := by
  have d0 : 0 < d := by linarith
  have e : 1 / d * d = 1 := by field_simp
  -- `X = d t`, `x = d s`
  have hX : d - 1 - d * s ≤ d * t := by nlinarith [mul_le_mul_of_nonneg_left ht d0.le]
  set x := d * s with hx
  have x0 : 0 ≤ x := mul_nonneg d0.le s0
  have x1 : x ≤ d / 10 := by rw [hx]; nlinarith
  have hpos : 0 < d - 1 - x := by linarith
  have h1 : (d - 1 - x) ^ 2 ≤ (d * t) ^ 2 := pow_le_pow_left₀ hpos.le hX 2
  have h2 : (d - 1 - x) * x ≤ d * t * x := mul_le_mul_of_nonneg_right hX x0
  have main : d * (d + 1) ≤ 1.865 * (d - 1 - x) ^ 2 + 1.366 * (d + 1) * ((d - 1 - x) * x) := by
    have hc : 0 ≤ (1.366 * (d + 1) - 1.865) * (x * (d / 10 - x)) :=
      mul_nonneg (by linarith) (mul_nonneg x0 (by linarith))
    have w0 : 0 ≤ x / (d / 10) := by positivity
    have w1 : 0 ≤ 1 - x / (d / 10) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact x1
    have e1 : 1.865 * (d - 1 - x) ^ 2 + 1.366 * (d + 1) * ((d - 1 - x) * x)
        = (1.366 * (d + 1) - 1.865) * (x * (d / 10 - x))
          + (1 - x / (d / 10)) * (1.865 * (d - 1) ^ 2)
          + x / (d / 10) * (1.865 * (0.9 * d - 1) ^ 2
            + 0.1366 * d * (d + 1) * (0.9 * d - 1)) := by
      field_simp; ring
    have a1 : d * (d + 1) ≤ 1.865 * (d - 1) ^ 2 := by nlinarith
    have a2 : d * (d + 1) ≤ 1.865 * (0.9 * d - 1) ^ 2 + 0.1366 * d * (d + 1) * (0.9 * d - 1) := by
      obtain ⟨y, rfl⟩ : ∃ y, d = 6 + y := ⟨d - 6, by ring⟩
      have y0 : 0 ≤ y := by linarith
      nlinarith [pow_nonneg y0 3, pow_nonneg y0 2]
    rw [e1]
    have m1 := mul_le_mul_of_nonneg_left a1 w1
    have m2 := mul_le_mul_of_nonneg_left a2 w0
    linarith
  have fin : d * (d + 1) ≤ 1.865 * (d * t) ^ 2 + 1.366 * (d + 1) * (d * t * x) := by
    have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1.366 * (d + 1))
    linarith
  have e3 : 1.865 * t ^ 2 * (1 / (d + 1)) + 1.366 * (t * s) - 1 / d
      = (1.865 * (d * t) ^ 2 + 1.366 * (d + 1) * (d * t * x) - d * (d + 1))
        / (d ^ 2 * (d + 1)) := by
    rw [hx]; field_simp
  have : 0 ≤ 1.865 * t ^ 2 * (1 / (d + 1)) + 1.366 * (t * s) - 1 / d := by
    rw [e3]; exact div_nonneg (by linarith) (by positivity)
  linarith

set_option maxHeartbeats 1600000 in
-- one long proof with many local definitions
variable (G) in
/-- **Theorem 2.** If all degrees are at least `6` and at most `Δ`, then the sum of the `i`-th largest
and the `i`-th smallest eigenvalue of the random walk is at most `1 - 1 / Δ`, for every `i`. -/
theorem walk_pair_all {Δ : ℝ} (hd6 : ∀ v, 6 ≤ G.degree v) (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ)
    (i : Fin (Fintype.card V)) :
    (walk_herm G).eigenvalues₀ i + (walk_herm G).eigenvalues₀ i.rev ≤ 1 - 1 / Δ := by
  wlog hir : i ≤ i.rev generalizing i
  · have := this i.rev (by rw [Fin.rev_rev]; exact (le_total _ _).resolve_left hir)
    rw [Fin.rev_rev] at this; linarith
  have hd : ∀ v, 1 ≤ G.degree v := fun v => le_trans (by norm_num) (hd6 v)
  set hN := walk_herm G with hNdef
  set l := hN.eigenvalues₀ with hl
  set t := l i with ht
  set T := 1 - 1 / Δ with hT
  rcases lt_or_ge T t with h1 | h1
  · exact walk_pair G hd hΔ i h1
  by_contra hcon
  push Not at hcon
  have hanti := hN.eigenvalues₀_antitone
  have hst : l i.rev ≤ t := hanti hir
  set s := T - t with hs
  have s0 : 0 ≤ s := by linarith
  have hsl : s < l i.rev := by linarith
  have d6 : ∀ v, (6 : ℝ) ≤ G.degree v := fun v => by exact_mod_cast hd6 v
  have hΔ6 : 6 ≤ Δ := (d6 (idx i)).trans (hΔ _)
  -- a smallest degree
  obtain ⟨v₀, -, hv₀⟩ := (univ : Finset V).exists_min_image (fun v => G.degree v)
    ⟨idx i, mem_univ _⟩
  set δ : ℝ := (G.degree v₀ : ℝ) with hδ
  have hδ6 : 6 ≤ δ := d6 v₀
  have hδd : ∀ v, δ ≤ G.degree v := fun v => by
    rw [hδ]; exact_mod_cast hv₀ v (mem_univ v)
  have hδT : 1 - 1 / δ ≤ T := by
    have : 1 / Δ ≤ 1 / δ := one_div_le_one_div_of_le (by linarith) (hΔ v₀)
    linarith
  have hδ' : 1 / δ ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hδ6
  have δ' : 0 < 1 / δ := by positivity
  have t0 : 0 < t := by linarith
  have htT : T / 2 < t := by linarith
  -- counting functions
  let lo : ℝ → ℝ := fun e => if e ≤ s then 1 else 0
  let hi : ℝ → ℝ := fun e => if t ≤ e then 1 else 0
  set P := ∑ k, hi (l k) with hP
  set W := ∑ k, lo (l k) with hW
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set Rm := n - P - W with hRm
  have hlt : s < t := lt_of_lt_of_le hsl hst
  have cP : (i : ℝ) + 1 ≤ P := by
    calc (i : ℝ) + 1 = ∑ k ∈ Iic i, (1 : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one, Fin.card_Iic]; push_cast; rfl
      _ ≤ ∑ k ∈ Iic i, hi (l k) := by
          refine sum_le_sum fun k hk => ?_
          have : t ≤ l k := hanti (mem_Iic.1 hk)
          simp [hi, this]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => by
          simp only [hi]; split_ifs <;> norm_num
  have cW : W ≤ i := by
    calc W = ∑ k ∈ Ioi i.rev, lo (l k) := by
          symm; refine sum_subset (subset_univ _) fun k _ hk => ?_
          have : l i.rev ≤ l k := hanti (not_lt.1 (by simpa using hk))
          have : ¬ l k ≤ s := by linarith
          simp [lo, this]
      _ ≤ ∑ k ∈ Ioi i.rev, (1 : ℝ) := sum_le_sum fun k _ => by
          simp only [lo]; split_ifs <;> norm_num
      _ = i := by
          rw [sum_const, nsmul_eq_mul, mul_one, Fin.card_Ioi, Fin.val_rev]
          have : Fintype.card V - 1 - (Fintype.card V - ((i : ℕ) + 1)) = i := by
            have := i.2; omega
          rw [this]
  have PW : W + 1 ≤ P := by linarith
  have W0 : 0 ≤ W := sum_nonneg fun k _ => by simp only [lo]; split_ifs <;> norm_num
  have R0 : 0 ≤ Rm := by
    have : Rm = ∑ k, (1 - hi (l k) - lo (l k)) := by
      simp only [hRm, hP, hW, hn, sum_sub_distrib]; simp
    rw [this]
    refine sum_nonneg fun k _ => ?_
    simp only [hi, lo]
    split_ifs with h2 h3 h3
    · linarith
    · norm_num
    · norm_num
    · norm_num
  -- traces
  have tr1 : ∑ k, l k = 0 := by
    have h1 := hN.trace_eq_sum_eigenvalues
    have h2 : (walk G).trace = 0 := by
      simp [Matrix.trace, walk, a]
    rw [h2] at h1
    have h3 := sum_eig hN id
    simp only [id] at h3
    rw [← h3]
    simpa using h1.symm
  set Mm := ∑ v, 1 / (G.degree v : ℝ) with hMm
  have tr2 : ∑ k, l k ^ 2 ≤ Mm := by
    have h3 := sum_eig hN (fun x => x ^ 2)
    rw [← h3, sum_sq_eig]
    have h4 : ∀ v u, walk G u v ^ 2 ≤
        (a G v u * (1 / (G.degree v : ℝ) ^ 2) + a G u v * (1 / (G.degree u : ℝ) ^ 2)) / 2 := by
      intro v u
      have hv : (0 : ℝ) < G.degree v := by linarith [d6 v]
      have hu : (0 : ℝ) < G.degree u := by linarith [d6 u]
      rw [walk, div_pow, mul_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le, pow_two (a G u v), a_sq,
        a_symm G v u, ← mul_add, mul_div_assoc, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (a_nonneg G u v)
      have : 0 ≤ (1 / (G.degree v : ℝ) - 1 / (G.degree u : ℝ)) ^ 2 := sq_nonneg _
      have e : ((G.degree u : ℝ) * G.degree v)⁻¹ = 1 / (G.degree v : ℝ) * (1 / (G.degree u : ℝ)) := by
        field_simp
      rw [e]
      have e2 : 1 / (G.degree v : ℝ) ^ 2 = (1 / (G.degree v : ℝ)) ^ 2 := by rw [div_pow, one_pow]
      have e3 : 1 / (G.degree u : ℝ) ^ 2 = (1 / (G.degree u : ℝ)) ^ 2 := by rw [div_pow, one_pow]
      rw [e2, e3]; nlinarith
    have h5 : ∑ v, ∑ u, a G v u * (1 / (G.degree v : ℝ) ^ 2) = Mm := by
      refine sum_congr rfl fun v _ => ?_
      have hv : (0 : ℝ) < G.degree v := by linarith [d6 v]
      rw [← sum_mul, sum_a]; field_simp
    have h6 : ∑ v, ∑ u, a G u v * (1 / (G.degree u : ℝ) ^ 2) = Mm := by
      rw [sum_comm]; exact h5
    calc _ ≤ ∑ v, ∑ u, (a G v u * (1 / (G.degree v : ℝ) ^ 2)
          + a G u v * (1 / (G.degree u : ℝ) ^ 2)) / 2 :=
          sum_le_sum fun v _ => sum_le_sum fun u _ => h4 v u
      _ = Mm := by
          simp only [← sum_div, sum_add_distrib]
          rw [h5, h6]; ring
  have Mn : Mm ≤ n * (1 / δ) := by
    calc Mm ≤ ∑ _v : V, 1 / δ := sum_le_sum fun v _ =>
          one_div_le_one_div_of_le (by linarith) (hδd v)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have K : ∀ κ : ℝ, 0 < κ →
      t ^ 2 * ((1 + 2 * κ) * P - κ ^ 2 * W) + Rm * (s * (s + 2 * κ * t)) ≤ Mm := by
    intro κ hκ
    have ct : 0 ≤ κ * t := by positivity
    have lhs : t ^ 2 * ((1 + 2 * κ) * P - κ ^ 2 * W) + Rm * (s * (s + 2 * κ * t))
        = ∑ k, (t ^ 2 * (1 + 2 * κ) * hi (l k) - (κ * t) ^ 2 * lo (l k)
          + (1 - hi (l k) - lo (l k)) * (s * (s + 2 * κ * t))) := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
      rw [← hP, ← hW]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hRm, hn]
      ring
    have rhs : ∑ k, (l k ^ 2 + 2 * (κ * t) * l k) ≤ Mm := by
      rw [sum_add_distrib, ← mul_sum, tr1]; linarith
    rw [lhs]
    refine le_trans (sum_le_sum fun k _ => ?_) rhs
    set e := l k
    simp only [lo, hi]
    by_cases h2 : t ≤ e
    · have h3 : ¬ e ≤ s := by linarith
      rw [if_pos h2, if_neg h3]
      have h5 : t ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ t0.le h2 2
      have h6 := mul_le_mul_of_nonneg_left h2 ct
      nlinarith
    · rw [if_neg h2]
      by_cases h3 : e ≤ s
      · rw [if_pos h3]; nlinarith [sq_nonneg (e + κ * t)]
      · rw [if_neg h3]
        push Not at h3
        have h5 : s ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ s0 h3.le 2
        have h6 := mul_le_mul_of_nonneg_left h3.le ct
        nlinarith
  have n0 : 0 < n := by linarith
  rcases le_total Rm (n / 2) with hr | hr
  · -- case 1
    have h2 := K 1 one_pos
    have h3 : t ^ 2 * (n - Rm) ≤ t ^ 2 * ((1 + 2 * 1) * P - 1 ^ 2 * W) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h4 : s * (s + 2 * 1 * t) = T ^ 2 - t ^ 2 := by rw [hs]; ring
    rw [h4] at h2
    have h5 : T ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    have h6 : 0 ≤ (n - 2 * Rm) * (4 * t ^ 2 - T ^ 2) := mul_nonneg (by linarith) (by linarith)
    have h7 : 0 ≤ Rm * T ^ 2 := mul_nonneg R0 (sq_nonneg _)
    have h8 : 4 * (1 / δ) < T ^ 2 := by
      have : (1 - 1 / δ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by linarith) hδT 2
      nlinarith
    have h9 := mul_lt_mul_of_pos_left h8 n0
    nlinarith
  rcases le_total (3 / 5 * (1 / δ)) s with h35 | h35
  · -- case 2
    have h2 := K (12 / 5) (by norm_num)
    have h3 : 0 ≤ t ^ 2 * ((1 + 2 * (12 / 5)) * P - (12 / 5) ^ 2 * W) :=
      mul_nonneg (sq_nonneg t) (by linarith)
    have h4 : n / 2 * (s * (s + 2 * (12 / 5) * t)) ≤ Rm * (s * (s + 2 * (12 / 5) * t)) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    have h5 : 3 / 5 * (1 / δ) * (1 - 8 / 5 * (1 / δ)) ≤ s * t := by nlinarith
    have h6 : 1 / δ < 12 / 5 * (s * t) := by nlinarith
    have h7 := mul_lt_mul_of_pos_left h6 n0
    have h8 : 0 ≤ n * s ^ 2 := by positivity
    nlinarith
  · -- case 3
    obtain ⟨S, hS, hcw⟩ := caro_wei G
    have hSW : (#S : ℝ) ≤ W := by
      rcases Nat.eq_zero_or_pos #S with h0 | h0
      · rw [h0]; simpa using W0
      have hSn : #S ≤ Fintype.card V := by rw [← card_univ]; exact card_le_card (subset_univ _)
      let j : Fin (Fintype.card V) := ⟨Fintype.card V - #S, by omega⟩
      have li : LinearIndependent ℝ (fun s : S => (Pi.single (s : V) (1 : ℝ) : V → ℝ)) :=
        (Pi.linearIndependent_single_one V ℝ).comp _ Subtype.val_injective
      have hj : l j ≤ 0 := by
        refine eigenvalue_le hN j
          (Submodule.span ℝ (Set.range fun s : S => (Pi.single (s : V) (1 : ℝ) : V → ℝ))) 0 ?_ ?_
        · rw [finrank_span_eq_card li, Fintype.card_coe]
          change _ ≤ #S + (Fintype.card V - #S); omega
        · intro z hz
          have hz0 : ∀ v ∉ S, z v = 0 := by
            intro v hv
            induction hz using Submodule.span_induction with
            | mem x h =>
              obtain ⟨s, rfl⟩ := h
              exact Pi.single_eq_of_ne (fun e => hv (by rw [e]; exact s.2)) _
            | zero => rfl
            | add x y _ _ hx hy => simp [hx, hy]
            | smul c x _ hx => simp [hx]
          have hu0 : ∀ v ∉ S, un G z v = 0 := fun v hv => by simp [un, hz0 v hv]
          rw [walk_quad, B_zero hS _ _ hu0 hu0, zero_mul]
      calc (#S : ℝ) = ∑ k ∈ Ici j, (1 : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_one, Fin.card_Ici]
            have : Fintype.card V - (j : ℕ) = #S := by
              change Fintype.card V - (Fintype.card V - #S) = #S; omega
            rw [this]
        _ ≤ ∑ k ∈ Ici j, lo (l k) := by
            refine sum_le_sum fun k hk => ?_
            have : l k ≤ l j := hanti (mem_Ici.1 hk)
            have : l k ≤ s := by linarith
            simp [lo, this]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => by
            simp only [lo]; split_ifs <;> norm_num
    have h2 := K 1.366 (by norm_num)
    have h3 : t ^ 2 * (1.865 * (W + 1)) ≤ t ^ 2 * ((1 + 2 * 1.366) * P - 1.366 ^ 2 * W) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg t)
    have h4 : n / 2 * (s * (s + 2 * 1.366 * t)) ≤ Rm * (s * (s + 2 * 1.366 * t)) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    have h5 : Mm ≤ 1.865 * t ^ 2 * (∑ v, 1 / ((G.degree v : ℝ) + 1)) + 1.366 * (t * s) * n := by
      have : ∑ v, (1.865 * t ^ 2 * (1 / ((G.degree v : ℝ) + 1)) + 1.366 * (t * s))
          = 1.865 * t ^ 2 * (∑ v, 1 / ((G.degree v : ℝ) + 1)) + 1.366 * (t * s) * n := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]; ring
      rw [← this]
      refine sum_le_sum fun v _ => vertex_arith (d6 v) s0 (by linarith) ?_
      have : 1 / Δ ≤ 1 / (G.degree v : ℝ) :=
        one_div_le_one_div_of_le (by linarith [d6 v]) (hΔ v)
      linarith
    have h6 : 1.865 * t ^ 2 * (∑ v, 1 / ((G.degree v : ℝ) + 1)) ≤ 1.865 * t ^ 2 * W :=
      mul_le_mul_of_nonneg_left (hcw.trans hSW) (by positivity)
    have h7 : 0 ≤ n * s ^ 2 := by positivity
    have h8 : 0 < t ^ 2 := by positivity
    nlinarith

end EigenvaluePairs

#print axioms EigenvaluePairs.walk_pair
#print axioms EigenvaluePairs.walk_pair_all
