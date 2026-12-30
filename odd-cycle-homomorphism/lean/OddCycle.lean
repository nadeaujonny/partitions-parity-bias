import NearSymmetry
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.Order.Chebyshev

open Finset Matrix

noncomputable section

/-!
# Graphs that are homomorphic to an odd cycle

Let `k` be odd and let `G` be a graph with `n` vertices and a homomorphism to the cycle `C_k`.
* `odd_cycle_adjacency`: `λ₁ + λₙ ≤ 4 n sin² (π / (2 k)) / k` for the adjacency eigenvalues.
* `odd_cycle_signless`: the same bound for the smallest eigenvalue of the signless Laplacian.

The proof and the code were written with Claude (Anthropic).
-/

namespace EigenvaluePairs

/-! ### Concavity of `sin² x / x` -/

lemma aux_neg {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ Real.pi) :
    y ^ 2 * Real.cos y - 2 * y * Real.sin y + 2 * (1 - Real.cos y) ≤ 0 := by
  let F : ℝ → ℝ := fun y => y ^ 2 * Real.cos y - 2 * y * Real.sin y + 2 * (1 - Real.cos y)
  have hd : ∀ x, HasDerivAt F (-(x ^ 2 * Real.sin x)) x := fun x => by
    have h := (((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_cos x)).sub
      (((hasDerivAt_id x).const_mul 2).mul (Real.hasDerivAt_sin x))).add
      (((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).const_mul 2)
    refine (h.congr_deriv ?_)
    simp only [id]; push_cast; ring
  have hanti : AntitoneOn F (Set.Icc 0 Real.pi) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le
    have := mul_nonneg (sq_nonneg x) this
    linarith
  have := hanti (Set.left_mem_Icc.2 Real.pi_pos.le) ⟨h0, h1⟩ h0
  simpa [F] using this

/-- `(1 - cos y) / y` -/
def gg (y : ℝ) : ℝ := (1 - Real.cos y) / y

lemma gg_concave : ConcaveOn ℝ (Set.Ioc 0 Real.pi) gg := by
  have hd : ∀ x, x ≠ 0 →
      HasDerivAt gg ((x * Real.sin x - (1 - Real.cos x)) / x ^ 2) x := fun x hx => by
    have h := ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).div (hasDerivAt_id x) hx
    refine h.congr_deriv ?_
    simp only [id, Pi.sub_apply]; ring
  have hd2 : ∀ x, x ≠ 0 →
      HasDerivAt (fun x => (x * Real.sin x - (1 - Real.cos x)) / x ^ 2)
        ((x ^ 2 * Real.cos x - 2 * x * Real.sin x + 2 * (1 - Real.cos x)) / x ^ 3) x := fun x hx => by
    have h := (((hasDerivAt_id x).mul (Real.hasDerivAt_sin x)).sub
      ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x))).div (hasDerivAt_pow 2 x)
      (pow_ne_zero 2 hx)
    refine h.congr_deriv ?_
    simp only [id, Pi.sub_apply, Pi.mul_apply]; field_simp; push_cast; ring
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioc _ _)
    (f' := fun x => (x * Real.sin x - (1 - Real.cos x)) / x ^ 2)
    (f'' := fun x => (x ^ 2 * Real.cos x - 2 * x * Real.sin x + 2 * (1 - Real.cos x)) / x ^ 3)
    (fun x hx => (hd x hx.1.ne').continuousAt.continuousWithinAt) ?_ ?_ ?_
  · intro x hx; rw [interior_Ioc] at hx; exact (hd x hx.1.ne').hasDerivWithinAt
  · intro x hx; rw [interior_Ioc] at hx; exact (hd2 x hx.1.ne').hasDerivWithinAt
  · intro x hx; rw [interior_Ioc] at hx
    exact div_nonpos_of_nonpos_of_nonneg (aux_neg hx.1.le hx.2.le) (pow_nonneg hx.1.le 3)

lemma jensen_gg {k : ℕ} (hk : 0 < k) (a : ℕ → ℝ) (a0 : ∀ i < k, 0 < a i)
    (a1 : ∑ i ∈ range k, a i = 1) :
    ∑ i ∈ range k, 2 * (1 - Real.cos (Real.pi * a i)) / a i
      ≤ 4 * k ^ 2 * Real.sin (Real.pi / (2 * k)) ^ 2 := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hp := Real.pi_pos
  have hle : ∀ i ∈ range k, a i ≤ 1 := fun i hi => a1 ▸
    single_le_sum (f := a) (fun j hj => (a0 j (mem_range.1 hj)).le) hi
  have h := gg_concave.le_map_sum (t := range k) (w := fun _ => (1 / k : ℝ))
    (p := fun i => Real.pi * a i) (fun _ _ => by positivity)
    (by rw [sum_const, card_range, nsmul_eq_mul]; field_simp)
    (fun i hi => ⟨mul_pos hp (a0 i (mem_range.1 hi)), by have := hle i hi; nlinarith⟩)
  simp only [smul_eq_mul, ← mul_sum, a1, mul_one] at h
  have e1 : ∑ i ∈ range k, 2 * (1 - Real.cos (Real.pi * a i)) / a i
      = 2 * Real.pi * ∑ i ∈ range k, gg (Real.pi * a i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := (a0 i (mem_range.1 hi)).ne'
    simp only [gg]; field_simp
  have e2 : gg (1 / k * Real.pi) = 2 * Real.sin (Real.pi / (2 * k)) ^ 2 * k / Real.pi := by
    have : Real.cos (1 / k * Real.pi) = 1 - 2 * Real.sin (Real.pi / (2 * k)) ^ 2 := by
      rw [show 1 / (k : ℝ) * Real.pi = 2 * (Real.pi / (2 * k)) by field_simp, Real.cos_two_mul,
        Real.cos_sq']; ring
    rw [gg, this]; field_simp; ring
  rw [e2] at h
  rw [e1]
  have h' : ∑ i ∈ range k, gg (Real.pi * a i)
      ≤ k * (2 * Real.sin (Real.pi / (2 * k)) ^ 2 * k / Real.pi) := by
    have := mul_le_mul_of_nonneg_left h k0.le
    rwa [← mul_assoc, mul_one_div_cancel k0.ne', one_mul] at this
  calc 2 * Real.pi * ∑ i ∈ range k, gg (Real.pi * a i)
      ≤ 2 * Real.pi * (k * (2 * Real.sin (Real.pi / (2 * k)) ^ 2 * k / Real.pi)) :=
        mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by field_simp; ring

/-! ### Weighted odd cycles -/

/-- the dual inequality for one real function -/
lemma dual_one {k : ℕ} {κ : ℝ} (κ0 : 0 ≤ κ) (a e : ℕ → ℝ) (a0 : ∀ i < k, 0 < a i)
    (e0 : ∀ i < k, 0 < e i)
    (H : ∀ f : ℕ → ℝ, f k = -f 0 →
      κ * ∑ i ∈ range k, a i * f i ^ 2 ≤ ∑ i ∈ range k, e i * (f (i + 1) - f i) ^ 2)
    (W : ℕ → ℝ) (hW : W k = -W 0) :
    κ * ∑ i ∈ range k, W (i + 1) ^ 2 / e i ≤ ∑ i ∈ range k, (W (i + 1) - W i) ^ 2 / a i := by
  let T : ℝ := ∑ i ∈ range k, W (i + 1) / e i
  let f : ℕ → ℝ := fun j => ∑ i ∈ range j, W (i + 1) / e i - T / 2
  have hf : ∀ i, f (i + 1) - f i = W (i + 1) / e i := fun i => by
    simp only [f, sum_range_succ]; ring
  have hfk : f k = -f 0 := by simp only [f, T, range_zero, sum_empty]; ring
  set E := ∑ i ∈ range k, W (i + 1) ^ 2 / e i with hE
  set N := ∑ i ∈ range k, (W (i + 1) - W i) ^ 2 / a i with hN
  have E0 : 0 ≤ E := sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (e0 i (mem_range.1 hi)).le
  have h1 := H f hfk
  have h2 : ∑ i ∈ range k, e i * (f (i + 1) - f i) ^ 2 = E := sum_congr rfl fun i hi => by
    have := (e0 i (mem_range.1 hi)).ne'
    rw [hf]; field_simp
  rw [h2] at h1
  have h3 : E = -∑ i ∈ range k, (W (i + 1) - W i) * f i := by
    have t := sum_range_sub (fun i => W i * f i) k
    rw [hW, hfk] at t
    have : ∑ i ∈ range k, (W (i + 1) * f (i + 1) - W i * f i)
        = E + ∑ i ∈ range k, (W (i + 1) - W i) * f i := by
      rw [hE, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have := hf i
      rw [show f (i + 1) = f i + W (i + 1) / e i by linarith]; ring
    rw [this] at t; linarith
  have h4 : E ^ 2 ≤ N * ∑ i ∈ range k, a i * f i ^ 2 := by
    rw [h3, neg_sq]
    refine sum_sq_le_sum_mul_sum_of_sq_eq_mul (range k)
      (fun i hi => div_nonneg (sq_nonneg _) (a0 i (mem_range.1 hi)).le)
      (fun i hi => mul_nonneg (a0 i (mem_range.1 hi)).le (sq_nonneg _)) fun i hi => ?_
    have := (a0 i (mem_range.1 hi)).ne'
    field_simp
  have N0 : 0 ≤ N := sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (a0 i (mem_range.1 hi)).le
  rcases E0.eq_or_lt with hz | hz
  · rw [← hz, mul_zero]; exact N0
  · have h5 : E * (κ * E) ≤ E * N := by
      calc E * (κ * E) = κ * E ^ 2 := by ring
        _ ≤ κ * (N * ∑ i ∈ range k, a i * f i ^ 2) := mul_le_mul_of_nonneg_left h4 κ0
        _ = N * (κ * ∑ i ∈ range k, a i * f i ^ 2) := by ring
        _ ≤ N * E := mul_le_mul_of_nonneg_left h1 N0
        _ = _ := by ring
    exact le_of_mul_le_mul_left h5 hz

lemma dual_circle {k : ℕ} (hk : 0 < k) {κ : ℝ} (κ0 : 0 ≤ κ) (a e : ℕ → ℝ) (a0 : ∀ i < k, 0 < a i)
    (a1 : ∑ i ∈ range k, a i = 1) (e0 : ∀ i < k, 0 < e i)
    (H : ∀ f : ℕ → ℝ, f k = -f 0 →
      κ * ∑ i ∈ range k, a i * f i ^ 2 ≤ ∑ i ∈ range k, e i * (f (i + 1) - f i) ^ 2) :
    κ * ∑ i ∈ range k, 1 / e i ≤ 4 * k ^ 2 * Real.sin (Real.pi / (2 * k)) ^ 2 := by
  let M : ℕ → ℝ := fun j => Real.pi * ∑ i ∈ range j, a i
  have Mk : M k = Real.pi := by simp only [M, a1, mul_one]
  have M0 : M 0 = 0 := by simp [M]
  have Ms : ∀ i, M (i + 1) = M i + Real.pi * a i := fun i => by
    simp only [M, sum_range_succ]; ring
  have h1 := dual_one κ0 a e a0 e0 H (fun j => Real.cos (M j)) (by simp [Mk, M0])
  have h2 := dual_one κ0 a e a0 e0 H (fun j => Real.sin (M j)) (by simp [Mk, M0])
  refine le_trans ?_ (jensen_gg hk a a0 a1)
  have h3 := add_le_add h1 h2
  rw [← mul_add, ← sum_add_distrib, ← sum_add_distrib] at h3
  refine (le_of_eq ?_).trans (h3.trans (le_of_eq ?_))
  · congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← add_div, Real.cos_sq_add_sin_sq]
  · refine sum_congr rfl fun i _ => ?_
    rw [← add_div]
    congr 1
    have e1 : Real.cos (Real.pi * a i)
        = Real.cos (M (i + 1)) * Real.cos (M i) + Real.sin (M (i + 1)) * Real.sin (M i) := by
      rw [← Real.cos_sub, Ms]; congr 1; ring
    have e2 := Real.sin_sq_add_cos_sq (M (i + 1))
    have e3 := Real.sin_sq_add_cos_sq (M i)
    rw [e1]; linear_combination e2 + e3

/-! ### Graphs -/

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma hom_bound {k : ℕ} (hk : Odd k) (c : V → ℕ) (ck : ∀ v, c v < k)
    (hc : ∀ u v, G.Adj u v → c v = (c u + 1) % k ∨ c u = (c v + 1) % k)
    {κ : ℝ} {p : V → ℝ} (p0 : ∀ v, 0 ≤ p v) (p1 : ∑ v, p v ^ 2 = 1)
    (H : ∀ g : V → ℝ, 2 * (κ * ∑ v, p v ^ 2 * g v ^ 2)
      ≤ ∑ u, ∑ v, G.adjMatrix ℝ u v * (p u * p v * (g u + g v) ^ 2)) :
    κ ≤ 4 * Fintype.card V * Real.sin (Real.pi / (2 * k)) ^ 2 / k := by
  have k0 : 0 < k := hk.pos
  have k0' : (0 : ℝ) < k := by exact_mod_cast k0
  by_cases κ0 : 0 < κ
  swap
  · exact (not_lt.1 κ0).trans (by positivity)
  let a : ℕ → ℝ := fun i => ∑ v with c v = i, p v ^ 2
  let P : ℕ → ℝ := fun i => ∑ v with c v = i, p v
  let e : ℕ → ℝ := fun i => P i * P ((i + 1) % k)
  have P0 : ∀ i, 0 ≤ P i := fun i => sum_nonneg fun v _ => p0 v
  have maps : ∀ v ∈ (univ : Finset V), c v ∈ range k := fun v _ => mem_range.2 (ck v)
  have a1 : ∑ i ∈ range k, a i = 1 := by
    rw [← p1]; exact sum_fiberwise_of_maps_to maps _
  have aa : ∀ i, 0 ≤ a i := fun i => sum_nonneg fun v _ => sq_nonneg _
  -- the inequality on the cycle
  have HC : ∀ f : ℕ → ℝ, f k = -f 0 →
      κ * ∑ i ∈ range k, a i * f i ^ 2 ≤ ∑ i ∈ range k, e i * (f (i + 1) - f i) ^ 2 := by
    intro f hf
    let g : V → ℝ := fun v => (-1) ^ c v * f (c v)
    have h1 := H g
    have h2 : ∑ v, p v ^ 2 * g v ^ 2 = ∑ i ∈ range k, a i * f i ^ 2 := by
      rw [← sum_fiberwise_of_maps_to maps]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun v hv => ?_
      rw [← (mem_filter.1 hv).2]
      simp only [g]; rw [mul_pow, ← pow_mul, mul_comm (c v) 2, pow_mul]; norm_num
    let ind : V → V → ℕ → ℝ := fun u v i => if c u = i ∧ c v = (i + 1) % k then 1 else 0
    have i0 : ∀ u v i, 0 ≤ ind u v i := fun u v i => by simp only [ind]; split_ifs <;> norm_num
    let D : ℕ → ℝ := fun i => (f (i + 1) - f i) ^ 2
    have D0 : ∀ i, 0 ≤ D i := fun i => sq_nonneg _
    have one : ∀ u v, c v = (c u + 1) % k → (g u + g v) ^ 2 ≤ ∑ i ∈ range k, ind u v i * D i := by
      intro u v huv
      have h3 : ind u v (c u) * D (c u) ≤ ∑ i ∈ range k, ind u v i * D i :=
        single_le_sum (f := fun i => ind u v i * D i) (fun i _ => mul_nonneg (i0 u v i) (D0 i))
          (mem_range.2 (ck u))
      refine le_trans (le_of_eq ?_) h3
      have h4 : ind u v (c u) = 1 := by exact if_pos ⟨rfl, huv⟩
      rw [h4, one_mul]
      have s1 : ((-1 : ℝ) ^ c u) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hcu := ck u
      by_cases hlast : c u + 1 = k
      · have h5 : c v = 0 := by rw [huv, hlast, Nat.mod_self]
        have h6 : Even (c u) := by
          rcases hk with ⟨t, ht⟩; exact ⟨t, by omega⟩
        simp only [g, D, h5, hlast, h6.neg_one_pow, hf, pow_zero]; ring
      · have h5 : c v = c u + 1 := by rw [huv, Nat.mod_eq_of_lt (by omega)]
        simp only [g, D, h5, pow_succ]
        linear_combination (f (c u + 1) - f (c u)) ^ 2 * s1
    have pair : ∀ u v, G.adjMatrix ℝ u v * (p u * p v * (g u + g v) ^ 2)
        ≤ p u * p v * ∑ i ∈ range k, ind u v i * D i
          + p u * p v * ∑ i ∈ range k, ind v u i * D i := by
      intro u v
      have pp := mul_nonneg (p0 u) (p0 v)
      have n1 : 0 ≤ ∑ i ∈ range k, ind u v i * D i :=
        sum_nonneg fun i _ => mul_nonneg (i0 u v i) (D0 i)
      have n2 : 0 ≤ ∑ i ∈ range k, ind v u i * D i :=
        sum_nonneg fun i _ => mul_nonneg (i0 v u i) (D0 i)
      rw [SimpleGraph.adjMatrix_apply]
      split_ifs with huv
      · rw [one_mul, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ pp
        rcases hc u v huv with h | h
        · linarith [one u v h]
        · have := one v u h
          rw [add_comm (g v)] at this; linarith
      · rw [zero_mul]; exact add_nonneg (mul_nonneg pp n1) (mul_nonneg pp n2)
    have E4 : ∑ u, ∑ v, p u * p v * ∑ i ∈ range k, ind u v i * D i = ∑ i ∈ range k, e i * D i := by
      have h3 : ∀ i, e i * D i = ∑ u, ∑ v, p u * p v * (ind u v i * D i) := by
        intro i
        simp only [e, P]
        rw [sum_filter, sum_filter, sum_mul_sum, sum_mul]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun v _ => ?_
        simp only [ind]
        by_cases q1 : c u = i <;> by_cases q2 : c v = (i + 1) % k <;> simp [q1, q2]
      simp only [h3, mul_sum]
      conv_lhs => arg 2; ext u; rw [sum_comm]
      rw [sum_comm]
    have E5 : ∑ u, ∑ v, p u * p v * ∑ i ∈ range k, ind v u i * D i = ∑ i ∈ range k, e i * D i := by
      rw [← E4, sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    have h5 := h1.trans (sum_le_sum fun u _ => sum_le_sum fun v _ => pair u v)
    simp only [sum_add_distrib] at h5
    rw [E4, E5, h2] at h5
    change κ * _ ≤ ∑ i ∈ range k, e i * D i
    linarith
  by_cases hpos : ∀ i < k, 0 < P i
  swap
  · -- an empty class
    push Not at hpos
    obtain ⟨j, hj, hPj⟩ := hpos
    have hPj' : P j = 0 := le_antisymm hPj (P0 j)
    exfalso
    have h1 := HC (fun i => if i ≤ j then 1 else -1) (by simp [hj])
    have h2 : ∑ i ∈ range k, a i * (if i ≤ j then (1 : ℝ) else -1) ^ 2 = 1 := by
      refine Eq.trans (sum_congr rfl fun i _ => ?_) a1
      split_ifs <;> norm_num
    have h3 : ∑ i ∈ range k, e i * ((if i + 1 ≤ j then (1 : ℝ) else -1) - if i ≤ j then 1 else -1) ^ 2
        = 0 := by
      refine sum_eq_zero fun i _ => ?_
      by_cases hij : i = j
      · subst hij; simp only [e, hPj', zero_mul]
      · by_cases h4 : i ≤ j
        · rw [if_pos (by omega), if_pos h4]; ring
        · rw [if_neg (by omega), if_neg h4]; ring
    rw [h2, h3] at h1
    linarith
  have apos : ∀ i < k, 0 < a i := fun i hi => by
    refine lt_of_le_of_ne (aa i) fun h0 => ?_
    have h1 := (sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg (p v)).1 h0.symm
    have h2 : P i = 0 := sum_eq_zero fun v hv => by simpa using h1 v hv
    exact (hpos i hi).ne' h2
  have epos : ∀ i < k, 0 < e i := fun i hi => mul_pos (hpos i hi) (hpos _ (Nat.mod_lt _ k0))
  have main := dual_circle k0 κ0.le a e apos a1 epos HC
  set S := 4 * (k : ℝ) ^ 2 * Real.sin (Real.pi / (2 * k)) ^ 2 with hS
  set n : ℝ := (Fintype.card V : ℝ)
  -- the sum of the roots of the `e i`
  let x : ℕ → ℝ := fun i => √(e i)
  have xpos : ∀ i < k, 0 < x i := fun i hi => Real.sqrt_pos.2 (epos i hi)
  have shift : ∑ i ∈ range k, P ((i + 1) % k) = ∑ i ∈ range k, P i := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [sum_range_succ, sum_range_succ' (fun i => P i), Nat.mod_self]
    congr 1
    exact sum_congr rfl fun i hi => by
      rw [Nat.mod_eq_of_lt (by have := mem_range.1 hi; omega)]
  have sP : ∑ i ∈ range k, P i = ∑ v, p v := sum_fiberwise_of_maps_to maps _
  have x1 : (∑ i ∈ range k, x i) ^ 2 ≤ n := by
    have h1 : (∑ i ∈ range k, x i) ^ 2
        ≤ (∑ i ∈ range k, P i) * ∑ i ∈ range k, P ((i + 1) % k) :=
      sum_sq_le_sum_mul_sum_of_sq_eq_mul (range k) (fun i _ => P0 i) (fun i _ => P0 _)
        fun i hi => Real.sq_sqrt (epos i (mem_range.1 hi)).le
    rw [shift, sP, ← sq] at h1
    refine h1.trans ?_
    have h2 := sq_sum_le_card_mul_sum_sq (s := univ) (f := p)
    rw [p1, mul_one] at h2
    exact h2
  set X := ∑ i ∈ range k, x i
  set Y := ∑ i ∈ range k, 1 / x i
  set Z := ∑ i ∈ range k, 1 / e i
  have ne : (range k).Nonempty := ⟨0, mem_range.2 k0⟩
  have Xp : 0 < X := sum_pos (fun i hi => xpos i (mem_range.1 hi)) ne
  have Yp : 0 < Y := sum_pos (fun i hi => one_div_pos.2 (xpos i (mem_range.1 hi))) ne
  have y1 : (k : ℝ) ^ 2 ≤ X * Y := by
    have h1 := sum_sq_le_sum_mul_sum_of_sq_eq_mul (range k) (r := fun _ => (1 : ℝ)) (f := x)
      (g := fun i => 1 / x i) (fun i hi => (xpos i (mem_range.1 hi)).le)
      (fun i hi => (one_div_pos.2 (xpos i (mem_range.1 hi))).le) fun i hi => by
        have := (xpos i (mem_range.1 hi)).ne'
        field_simp
    simpa only [sum_const, card_range, nsmul_eq_mul, mul_one] using h1
  have z1 : Y ^ 2 ≤ k * Z := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := range k) (f := fun i => 1 / x i)
    rw [card_range] at h1
    refine h1.trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [div_pow, one_pow, Real.sq_sqrt (epos i (mem_range.1 hi)).le]
  have z2 : (k : ℝ) ^ 3 ≤ n * Z := by
    have h1 : ((k : ℝ) ^ 2) ^ 2 ≤ (X * Y) ^ 2 := pow_le_pow_left₀ (by positivity) y1 2
    have Z0 : 0 ≤ Z := sum_nonneg fun i hi => (one_div_pos.2 (epos i (mem_range.1 hi))).le
    have h2 : (X * Y) ^ 2 ≤ n * (k * Z) := by
      rw [mul_pow]; exact mul_le_mul x1 z1 (sq_nonneg _) (Nat.cast_nonneg _)
    have h3 : (k : ℝ) * k ^ 3 ≤ k * (n * Z) := by
      calc (k : ℝ) * k ^ 3 = (k ^ 2) ^ 2 := by ring
        _ ≤ n * (k * Z) := h1.trans h2
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 k0'
  have fin : κ * k ^ 3 ≤ n * S := by
    calc κ * (k : ℝ) ^ 3 ≤ κ * (n * Z) := mul_le_mul_of_nonneg_left z2 κ0.le
      _ = n * (κ * Z) := by ring
      _ ≤ n * S := mul_le_mul_of_nonneg_left main (Nat.cast_nonneg _)
  rw [le_div_iff₀ k0']
  have h9 : (k : ℝ) ^ 2 * (κ * k) ≤ k ^ 2 * (4 * n * Real.sin (Real.pi / (2 * k)) ^ 2) := by
    calc (k : ℝ) ^ 2 * (κ * k) = κ * k ^ 3 := by ring
      _ ≤ n * S := fin
      _ = _ := by rw [hS]; ring
  exact le_of_mul_le_mul_left h9 (by positivity)

/-- **Theorem.** If `G` has a homomorphism `c` to the odd cycle `C_k`, then
`λ₁ + λₙ ≤ 4 n sin² (π / (2 k)) / k`. -/
theorem odd_cycle_adjacency (hA : (G.adjMatrix ℝ).IsHermitian) (h : 0 < Fintype.card V)
    (h' : Fintype.card V - 1 < Fintype.card V) {k : ℕ} (hk : Odd k) (c : V → ℕ)
    (ck : ∀ v, c v < k) (hc : ∀ u v, G.Adj u v → c v = (c u + 1) % k ∨ c u = (c v + 1) % k) :
    hA.eigenvalues₀ ⟨0, h⟩ + hA.eigenvalues₀ ⟨Fintype.card V - 1, h'⟩
      ≤ 4 * Fintype.card V * Real.sin (Real.pi / (2 * k)) ^ 2 / k := by
  have hA0 : ∀ u v, 0 ≤ G.adjMatrix ℝ u v := fun u v => by
    rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  obtain ⟨p', p0', pp, hp'⟩ := exists_perron hA hA0 h
  have hb := form_bot hA h'
  set l := hA.eigenvalues₀ ⟨0, h⟩
  set b := hA.eigenvalues₀ ⟨Fintype.card V - 1, h'⟩
  have s0 : 0 < √(p' ⬝ᵥ p') := Real.sqrt_pos.2 pp
  set s := (√(p' ⬝ᵥ p'))⁻¹ with hs
  have s0' : 0 < s := inv_pos.2 s0
  obtain ⟨p, hpdef⟩ : ∃ p, p = s • p' := ⟨_, rfl⟩
  have p1 : ∑ v, p v ^ 2 = 1 := by
    have : ∑ v, p v ^ 2 = s ^ 2 * (p' ⬝ᵥ p') := by
      simp only [hpdef, dotProduct, mul_sum, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun v _ => by ring
    rw [this, hs, inv_pow, Real.sq_sqrt pp.le, inv_mul_cancel₀ pp.ne']
  have p0 : ∀ v, 0 ≤ p v := fun v => by rw [hpdef]; exact mul_nonneg s0'.le (p0' v)
  have hp : G.adjMatrix ℝ *ᵥ p = l • p := by rw [hpdef, mulVec_smul, hp', smul_comm]
  refine hom_bound G hk c ck hc p0 p1 fun g => ?_
  let a : V → V → ℝ := fun u v => G.adjMatrix ℝ u v
  have as : ∀ u v, a u v = a v u := fun u v => by
    simp only [a, SimpleGraph.adjMatrix_apply, G.adj_comm]
  have E1 : l * ∑ v, p v ^ 2 * g v ^ 2 = ∑ u, ∑ v, a u v * (p u * p v) * g u ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    have h1 := congrFun hp u
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    calc l * (p u ^ 2 * g u ^ 2) = g u ^ 2 * p u * (l * p u) := by ring
      _ = _ := by rw [← h1, mul_sum]; exact sum_congr rfl fun v _ => by simp only [a]; ring
  have E1' : l * ∑ v, p v ^ 2 * g v ^ 2 = ∑ u, ∑ v, a u v * (p u * p v) * g v ^ 2 := by
    rw [E1, sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [as]; ring
  have E2 := hb fun v => p v * g v
  have E3 : (fun v => p v * g v) ⬝ᵥ (fun v => p v * g v) = ∑ v, p v ^ 2 * g v ^ 2 :=
    sum_congr rfl fun v _ => by ring
  have E4 : (fun v => p v * g v) ⬝ᵥ G.adjMatrix ℝ *ᵥ (fun v => p v * g v)
      = ∑ u, ∑ v, a u v * (p u * p v) * (g u * g v) := by
    simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp only [a]; ring
  rw [E3, E4] at E2
  have E5 : ∑ u, ∑ v, G.adjMatrix ℝ u v * (p u * p v * (g u + g v) ^ 2)
      = ∑ u, ∑ v, a u v * (p u * p v) * g u ^ 2 + ∑ u, ∑ v, a u v * (p u * p v) * g v ^ 2
        + 2 * ∑ u, ∑ v, a u v * (p u * p v) * (g u * g v) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp only [a]; ring
  rw [E5, ← E1, ← E1']
  linarith

/-- **Theorem.** If `G` has a homomorphism `c` to the odd cycle `C_k`, then the smallest eigenvalue
of its signless Laplacian is at most `4 n sin² (π / (2 k)) / k`. -/
theorem odd_cycle_signless
    (hQ : (diagonal (fun v => (G.degree v : ℝ)) + G.adjMatrix ℝ).IsHermitian)
    (h : 0 < Fintype.card V) (h' : Fintype.card V - 1 < Fintype.card V) {k : ℕ} (hk : Odd k)
    (c : V → ℕ) (ck : ∀ v, c v < k)
    (hc : ∀ u v, G.Adj u v → c v = (c u + 1) % k ∨ c u = (c v + 1) % k) :
    hQ.eigenvalues₀ ⟨Fintype.card V - 1, h'⟩
      ≤ 4 * Fintype.card V * Real.sin (Real.pi / (2 * k)) ^ 2 / k := by
  have hb := form_bot hQ h'
  set q := hQ.eigenvalues₀ ⟨Fintype.card V - 1, h'⟩
  have n0 : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 h
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (√(Fintype.card V : ℝ))⁻¹ := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have t2 : t ^ 2 = 1 / Fintype.card V := by rw [ht, inv_pow, Real.sq_sqrt n0.le, one_div]
  refine hom_bound G hk c ck hc (p := fun _ => t) (fun _ => t0) ?_ fun g => ?_
  · rw [sum_const, card_univ, nsmul_eq_mul, t2]; field_simp
  let a : V → V → ℝ := fun u v => G.adjMatrix ℝ u v
  have as : ∀ u v, a u v = a v u := fun u v => by
    simp only [a, SimpleGraph.adjMatrix_apply, G.adj_comm]
  have E1 : g ⬝ᵥ diagonal (fun v => (G.degree v : ℝ)) *ᵥ g = ∑ u, ∑ v, a u v * g u ^ 2 := by
    rw [dotProduct]
    refine sum_congr rfl fun u _ => ?_
    have h1 : (G.degree u : ℝ) = ∑ v, a u v := by
      simp only [a, SimpleGraph.adjMatrix_apply, sum_boole]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 2; ext v; simp
    rw [mulVec_diagonal, h1, ← sum_mul]; ring
  have E1' : g ⬝ᵥ diagonal (fun v => (G.degree v : ℝ)) *ᵥ g = ∑ u, ∑ v, a u v * g v ^ 2 := by
    rw [E1, sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [as]
  have E2 := hb g
  rw [add_mulVec, dotProduct_add] at E2
  have E4 : g ⬝ᵥ G.adjMatrix ℝ *ᵥ g = ∑ u, ∑ v, a u v * (g u * g v) := by
    simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp only [a]; ring
  have E3 : g ⬝ᵥ g = ∑ v, g v ^ 2 := sum_congr rfl fun v _ => by ring
  have E5 : ∑ u, ∑ v, G.adjMatrix ℝ u v * (t * t * (g u + g v) ^ 2)
      = t ^ 2 * (∑ u, ∑ v, a u v * g u ^ 2 + ∑ u, ∑ v, a u v * g v ^ 2
        + 2 * ∑ u, ∑ v, a u v * (g u * g v)) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp only [a]; ring
  rw [E5, ← E1, ← E1', ← E4, ← mul_sum, ← E3]
  have := mul_le_mul_of_nonneg_left E2 (sq_nonneg t)
  linarith

end EigenvaluePairs

#print axioms EigenvaluePairs.odd_cycle_adjacency
#print axioms EigenvaluePairs.odd_cycle_signless
