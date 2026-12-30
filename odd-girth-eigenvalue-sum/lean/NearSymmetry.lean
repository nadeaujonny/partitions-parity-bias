import EigenvaluePairs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset Matrix

noncomputable section

/-!
# The smallest eigenvalue of a sparse graph

`near_symmetry`: let the edges of a graph be oriented such that every vertex has at most `k` outgoing
edges, and let the largest adjacency eigenvalue `λ₁` be larger than `1`. Then the smallest one satisfies
`λ₁ + λₙ ≤ (4 π² k / e²) λ₁ / (log λ₁)²`. The orientation is given by the sets `o v` of heads.

The proof and the code were written with Claude (Anthropic).
-/

namespace EigenvaluePairs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The scalar inequality -/

lemma cos_bound (x : ℝ) : 1 + Real.cos (Real.pi * x) ≤ Real.pi ^ 2 / 2 * (1 - |x|) ^ 2 := by
  have h1 : Real.cos (Real.pi * x) = -Real.cos (Real.pi * (1 - |x|)) := by
    rw [mul_sub, mul_one, Real.cos_pi_sub, neg_neg]
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    rw [mul_neg, Real.cos_neg]
  have h2 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * (1 - |x|))
  rw [h1]; nlinarith

/-- `L² e^{-L} ≤ 4 / e²` -/
lemma sq_exp {L : ℝ} (hL : 0 ≤ L) : L ^ 2 * Real.exp (-L) ≤ 4 * Real.exp (-2) := by
  have h1 : L / 2 ≤ Real.exp (L / 2 - 1) := by
    have := Real.add_one_le_exp (L / 2 - 1); linarith
  have h2 : (L / 2) ^ 2 ≤ Real.exp (L / 2 - 1) ^ 2 := by gcongr
  have h3 : Real.exp (L / 2 - 1) ^ 2 = Real.exp L * Real.exp (-2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have h4 : Real.exp L * Real.exp (-L) = 1 := by rw [← Real.exp_add]; simp
  have h5 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-L)).le
  have h6 : Real.exp L * Real.exp (-2) * Real.exp (-L) = Real.exp (-2) := by
    rw [mul_right_comm, h4, one_mul]
  rw [h3, h6] at h5
  linarith

/-- the estimate for one edge from `t` to `j` -/
lemma edge_bound {l x y : ℝ} (hl : 1 < l) (hx : 0 < x) (hy : 0 < y) (h1 : y ≤ l * x) (h2 : x ≤ l * y) :
    x * y * (1 - |Real.log x / Real.log l - Real.log y / Real.log l|) ^ 2
      ≤ x ^ 2 * (4 * Real.exp (-2) * l / Real.log l ^ 2) := by
  have hl0 : 0 < l := by linarith
  have ll : 0 < Real.log l := Real.log_pos hl
  set L := Real.log l + Real.log x - Real.log y with hL
  have L0 : 0 ≤ L := by
    have := Real.log_le_log hy h1
    rw [Real.log_mul hl0.ne' hx.ne'] at this; linarith
  have b2 : Real.log x ≤ Real.log l + Real.log y := by
    have := Real.log_le_log hx h2
    rwa [Real.log_mul hl0.ne' hy.ne'] at this
  have hy' : y = l * x * Real.exp (-L) := by
    rw [hL, show -(Real.log l + Real.log x - Real.log y) = Real.log y - (Real.log l + Real.log x) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_log hy, Real.exp_log hl0, Real.exp_log hx]
    field_simp
  have e1 : |Real.log x / Real.log l - Real.log y / Real.log l|
      = |Real.log x - Real.log y| / Real.log l := by
    rw [← sub_div, abs_div, abs_of_pos ll]
  have e2 : 1 - |Real.log x - Real.log y| / Real.log l
      = (Real.log l - |Real.log x - Real.log y|) / Real.log l := by field_simp
  have b3 : 0 ≤ Real.log l - |Real.log x - Real.log y| := by
    have : |Real.log x - Real.log y| ≤ Real.log l := by
      rw [abs_le]; constructor <;> linarith
    linarith
  have b4 : Real.log l - |Real.log x - Real.log y| ≤ L := by
    have := neg_abs_le (Real.log x - Real.log y); linarith
  have b5 : (Real.log l - |Real.log x - Real.log y|) ^ 2 ≤ L ^ 2 := by gcongr
  rw [e1, e2, div_pow]
  have h3 := sq_exp L0
  have h4 : x * y * L ^ 2 ≤ x ^ 2 * (4 * Real.exp (-2) * l) := by
    calc x * y * L ^ 2 = x ^ 2 * l * (L ^ 2 * Real.exp (-L)) := by
          conv_lhs => rw [hy']
          ring
      _ ≤ x ^ 2 * l * (4 * Real.exp (-2)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have h5 := (mul_le_mul_of_nonneg_left b5 (mul_pos hx hy).le).trans h4
  rw [mul_div_assoc', mul_div_assoc']
  exact div_le_div_of_nonneg_right h5 (by positivity)

/-! ### A nonnegative eigenvector -/

variable {M : Matrix V V ℝ} (hM : M.IsHermitian)

include hM in
lemma form_top (h : 0 < Fintype.card V) (x : V → ℝ) :
    x ⬝ᵥ M *ᵥ x ≤ hM.eigenvalues₀ ⟨0, h⟩ * (x ⬝ᵥ x) := by
  obtain ⟨U, h1, h2⟩ := exists_low hM ⟨0, h⟩
  have : U = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using h1)
  exact h2 x (this ▸ Submodule.mem_top)

include hM in
lemma form_bot (h : Fintype.card V - 1 < Fintype.card V) (x : V → ℝ) :
    hM.eigenvalues₀ ⟨Fintype.card V - 1, h⟩ * (x ⬝ᵥ x) ≤ x ⬝ᵥ M *ᵥ x := by
  obtain ⟨U, h1, h2⟩ := exists_high hM ⟨Fintype.card V - 1, h⟩
  have : U = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [h1, Module.finrank_fintype_fun_eq_card]; simp only; omega)
  exact h2 x (this ▸ Submodule.mem_top)

include hM in
/-- a vector with the largest possible value of the form is an eigenvector -/
lemma eig_of_form (h : 0 < Fintype.card V) (x : V → ℝ)
    (hx : hM.eigenvalues₀ ⟨0, h⟩ * (x ⬝ᵥ x) ≤ x ⬝ᵥ M *ᵥ x) :
    M *ᵥ x = hM.eigenvalues₀ ⟨0, h⟩ • x := by
  set l := hM.eigenvalues₀ ⟨0, h⟩
  have hle : ∀ j, hM.eigenvalues j ≤ l := fun j => by
    obtain ⟨i, rfl⟩ := (idx (V := V)).surjective j
    rw [eig_idx]; exact hM.eigenvalues₀_antitone (Fin.mk_le_of_le_val (Nat.zero_le _))
  have h1 : ∑ j, (l - hM.eigenvalues j) * co hM j x ^ 2 ≤ 0 := by
    have e1 := quad_eq hM x
    have e2 := sum_co_mul hM x x
    have : ∑ j, (l - hM.eigenvalues j) * co hM j x ^ 2 = l * (x ⬝ᵥ x) - x ⬝ᵥ M *ᵥ x := by
      rw [e1, ← e2, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    linarith
  have h2 : ∀ j, (l - hM.eigenvalues j) * co hM j x ^ 2 = 0 := fun j =>
    (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (by linarith [hle j]) (sq_nonneg _)).1
      (le_antisymm h1 (sum_nonneg fun j _ => mul_nonneg (by linarith [hle j]) (sq_nonneg _))) j
      (mem_univ j)
  have h3 : ∀ j, co hM j (M *ᵥ x - l • x) = 0 := fun j => by
    have e : co hM j (M *ᵥ x - l • x) = co hM j (M *ᵥ x) - l * co hM j x := by
      simp [co, dotProduct_sub, dotProduct_smul]
    rw [e, co_mulVec]
    rcases mul_eq_zero.1 (h2 j) with h | h
    · have : hM.eigenvalues j = l := by linarith
      rw [this]; ring
    · have : co hM j x = 0 := by simpa using h
      rw [this]; ring
  have h4 : (M *ᵥ x - l • x) ⬝ᵥ (M *ᵥ x - l • x) = 0 := by
    rw [← sum_co_mul hM]; exact sum_eq_zero fun j _ => by rw [h3]; ring
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h4)

include hM in
/-- a nonnegative eigenvector for the largest eigenvalue of a nonnegative matrix -/
lemma exists_perron (h0 : ∀ u v, 0 ≤ M u v) (h : 0 < Fintype.card V) :
    ∃ p : V → ℝ, (∀ v, 0 ≤ p v) ∧ 0 < p ⬝ᵥ p ∧ M *ᵥ p = hM.eigenvalues₀ ⟨0, h⟩ • p := by
  obtain ⟨U, h1, h2⟩ := exists_high hM ⟨0, h⟩
  have hne : U ≠ ⊥ := by
    rintro rfl; simp at h1
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let p : V → ℝ := fun v => |x v|
  have pp : p ⬝ᵥ p = x ⬝ᵥ x := sum_congr rfl fun v _ => abs_mul_abs_self _
  have xx : 0 < x ⬝ᵥ x :=
    lt_of_le_of_ne (sum_nonneg fun v _ => mul_self_nonneg _) fun e =>
      x0 (dotProduct_self_eq_zero.1 e.symm)
  refine ⟨p, fun v => abs_nonneg _, by rw [pp]; exact xx, eig_of_form hM h p ?_⟩
  rw [pp]
  refine (h2 x hx).trans ?_
  simp only [dotProduct, mulVec, mul_sum]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  calc x u * (M u v * x v) = M u v * (x u * x v) := by ring
    _ ≤ M u v * |x u * x v| := mul_le_mul_of_nonneg_left (le_abs_self _) (h0 u v)
    _ = _ := by rw [abs_mul]; ring

/-! ### The theorem -/

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem near_symmetry (hA : (G.adjMatrix ℝ).IsHermitian) (h : 0 < Fintype.card V)
    (h' : Fintype.card V - 1 < Fintype.card V) {k : ℕ} (o : V → Finset V)
    (ho : ∀ u v, G.Adj u v → v ∈ o u ∨ u ∈ o v) (hk : ∀ v, #(o v) ≤ k)
    (hl : 1 < hA.eigenvalues₀ ⟨0, h⟩) :
    hA.eigenvalues₀ ⟨0, h⟩ + hA.eigenvalues₀ ⟨Fintype.card V - 1, h'⟩
      ≤ 4 * Real.pi ^ 2 * k * Real.exp (-2) * hA.eigenvalues₀ ⟨0, h⟩
          / Real.log (hA.eigenvalues₀ ⟨0, h⟩) ^ 2 := by
  have hA0 : ∀ u v, 0 ≤ G.adjMatrix ℝ u v := fun u v => by
    rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  obtain ⟨p, p0, pp, hp⟩ := exists_perron hA hA0 h
  have hb := form_bot hA h'
  set l := hA.eigenvalues₀ ⟨0, h⟩ with hldef
  set b := hA.eigenvalues₀ ⟨Fintype.card V - 1, h'⟩
  have l0 : 0 < l := by linarith
  have ll : 0 < Real.log l := Real.log_pos hl
  -- neighbours have comparable entries
  have nb : ∀ u v, G.Adj u v → p v ≤ l * p u := fun u v huv => by
    have h1 := congrFun hp u
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    have h2 := single_le_sum (f := fun w => G.adjMatrix ℝ u w * p w)
      (fun w _ => mul_nonneg (hA0 u w) (p0 w)) (mem_univ v)
    simpa [SimpleGraph.adjMatrix_apply, huv] using h2
  let φ : V → ℝ := fun v => Real.log (p v) / Real.log l
  let c : V → ℝ := fun v => p v * Real.cos (Real.pi * φ v)
  let s : V → ℝ := fun v => p v * Real.sin (Real.pi * φ v)
  have form : ∀ x : V → ℝ, x ⬝ᵥ G.adjMatrix ℝ *ᵥ x = ∑ u, ∑ v, G.adjMatrix ℝ u v * (x u * x v) :=
    fun x => by
      simp only [dotProduct, mulVec, mul_sum]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have n1 : c ⬝ᵥ c + s ⬝ᵥ s = p ⬝ᵥ p := by
    simp only [dotProduct, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have := Real.sin_sq_add_cos_sq (Real.pi * φ v)
    simp only [c, s]; linear_combination p v ^ 2 * this
  have n2 : l * (p ⬝ᵥ p) = ∑ u, ∑ v, G.adjMatrix ℝ u v * (p u * p v) := by
    rw [← form, hp, dotProduct_smul, smul_eq_mul]
  have n3 : b * (p ⬝ᵥ p)
      ≤ ∑ u, ∑ v, G.adjMatrix ℝ u v * (p u * p v * Real.cos (Real.pi * (φ u - φ v))) := by
    have h1 := hb c
    have h2 := hb s
    rw [← n1, mul_add]
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    rw [form, form, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sub, Real.cos_sub]; simp only [c, s]; ring
  -- the cost of an ordered pair
  let K : ℝ := 4 * Real.exp (-2) * l / Real.log l ^ 2
  have K0 : 0 ≤ K := by positivity
  let g : V → V → ℝ := fun u v => p u * p v * (1 - |φ u - φ v|) ^ 2
  have gs : ∀ u v, g u v = g v u := fun u v => by
    simp only [g]; rw [abs_sub_comm, mul_comm (p u)]
  have g0 : ∀ u v, 0 ≤ g u v := fun u v =>
    mul_nonneg (mul_nonneg (p0 u) (p0 v)) (sq_nonneg _)
  have gK : ∀ u v, G.Adj u v → g u v ≤ p u ^ 2 * K := fun u v huv => by
    rcases (p0 u).eq_or_lt with hu | hu
    · simp [g, ← hu]
    · have h1 := nb v u huv.symm
      have hv : 0 < p v := by
        by_contra hc
        have : p v = 0 := le_antisymm (not_lt.1 hc) (p0 v)
        rw [this, mul_zero] at h1; linarith
      exact edge_bound hl hu hv (nb u v huv) h1
  have t1 : ∀ u, ∑ v ∈ o u, G.adjMatrix ℝ u v * g u v ≤ k * (p u ^ 2 * K) := fun u => by
    calc _ ≤ ∑ v ∈ o u, p u ^ 2 * K := sum_le_sum fun v _ => by
          rw [SimpleGraph.adjMatrix_apply]
          split_ifs with huv
          · rw [one_mul]; exact gK u v huv
          · rw [zero_mul]; positivity
      _ = #(o u) * (p u ^ 2 * K) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk u) (by positivity)
  have t2 : ∑ u, ∑ v, G.adjMatrix ℝ u v * g u v ≤ 2 * ∑ u, ∑ v ∈ o u, G.adjMatrix ℝ u v * g u v := by
    have e1 : ∀ u v, G.adjMatrix ℝ u v * g u v
        ≤ (if v ∈ o u then G.adjMatrix ℝ u v * g u v else 0)
          + (if u ∈ o v then G.adjMatrix ℝ v u * g v u else 0) := fun u v => by
      have q0 := mul_nonneg (hA0 u v) (g0 u v)
      have q1 := mul_nonneg (hA0 v u) (g0 v u)
      by_cases huv : G.Adj u v
      · have sy : G.adjMatrix ℝ v u * g v u = G.adjMatrix ℝ u v * g u v := by
          rw [gs v u]; simp [SimpleGraph.adjMatrix_apply, huv, huv.symm]
        rcases ho u v huv with h1 | h1
        · rw [if_pos h1]; split_ifs <;> linarith
        · rw [if_pos h1, sy]; split_ifs <;> linarith
      · have hvu : ¬G.Adj v u := fun h => huv h.symm
        simp [SimpleGraph.adjMatrix_apply, huv, hvu]
    refine (sum_le_sum fun u _ => sum_le_sum fun v _ => e1 u v).trans (le_of_eq ?_)
    simp only [sum_add_distrib]
    have e2 : ∑ u, ∑ v, (if u ∈ o v then G.adjMatrix ℝ v u * g v u else 0)
        = ∑ u, ∑ v, (if v ∈ o u then G.adjMatrix ℝ u v * g u v else 0) := sum_comm
    rw [e2]
    simp only [sum_ite_mem, univ_inter]; ring
  have t3 : ∑ u, ∑ v ∈ o u, G.adjMatrix ℝ u v * g u v ≤ k * K * (p ⬝ᵥ p) := by
    refine (sum_le_sum fun u _ => t1 u).trans (le_of_eq ?_)
    rw [dotProduct, mul_sum]; exact sum_congr rfl fun u _ => by ring
  have t4 : (l + b) * (p ⬝ᵥ p) ≤ Real.pi ^ 2 / 2 * ∑ u, ∑ v, G.adjMatrix ℝ u v * g u v := by
    rw [add_mul, n2]
    refine (add_le_add_right n3 _).trans ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun v _ => ?_
    have h1 := cos_bound (φ u - φ v)
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (hA0 u v) (mul_nonneg (p0 u) (p0 v)))
    simp only [g]; linarith
  have t5 : (l + b) * (p ⬝ᵥ p) ≤ Real.pi ^ 2 * (k * K) * (p ⬝ᵥ p) := by
    have hpi : 0 ≤ Real.pi ^ 2 / 2 := by positivity
    have := mul_le_mul_of_nonneg_left (t2.trans (mul_le_mul_of_nonneg_left t3 zero_le_two)) hpi
    linarith
  have := le_of_mul_le_mul_right t5 pp
  refine this.trans (le_of_eq ?_)
  simp only [K]; ring

end EigenvaluePairs

#print axioms EigenvaluePairs.near_symmetry
