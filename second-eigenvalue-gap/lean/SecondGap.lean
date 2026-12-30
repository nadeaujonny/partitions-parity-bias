import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

open Finset

noncomputable section

/-!
# The sharp gap between the second largest adjacency and Laplacian eigenvalues

`second_eigenvalue_gap`: for a connected simple graph whose second largest adjacency eigenvalue
`lam` is larger than 2, the second largest Laplacian eigenvalue is at least
`lam + 1 + (k + 2 - √(k ^ 2 + 4 k)) / 2` with `k = ⌈lam⌉`.

Eigenvalues are given by orthonormal eigenbases indexed by the vertices. That a number is at most
the second largest one of a list, or at least the second largest one, is expressed by two indices.
The case of equality is not in this file. The proof and the code were written with Claude
(Anthropic).
-/

namespace SecondGap

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- entries of the adjacency matrix -/
def adj (u v : V) : ℝ := if G.Adj u v then 1 else 0

omit [Fintype V] [DecidableEq V] in
lemma adj_nonneg (u v : V) : 0 ≤ adj G u v := by unfold adj; split_ifs <;> norm_num
omit [Fintype V] [DecidableEq V] in
lemma adj_symm (u v : V) : adj G u v = adj G v u := by unfold adj; simp only [G.adj_comm]
omit [Fintype V] [DecidableEq V] in
lemma adj_one {u v : V} (h : G.Adj u v) : adj G u v = 1 := if_pos h
omit [Fintype V] [DecidableEq V] in
lemma adj_zero {u v : V} (h : ¬ G.Adj u v) : adj G u v = 0 := if_neg h

/-- twice the energy of `x` on the edges inside `P` -/
def EP (P : Finset V) (x : V → ℝ) : ℝ := ∑ p ∈ P, ∑ q ∈ P, adj G p q * (x p - x q) ^ 2

/-- the number `g_k`, the smaller root of `x ^ 2 - (k + 2) x + 1` -/
def gap (k : ℕ) : ℝ := (k + 2 - √((k : ℝ) ^ 2 + 4 * k)) / 2

/-! ### The number `gap k` -/

lemma gap_eq (k : ℕ) : gap k ^ 2 - (k + 2) * gap k + 1 = 0 := by
  have h : √((k : ℝ) ^ 2 + 4 * k) ^ 2 = (k : ℝ) ^ 2 + 4 * k := Real.sq_sqrt (by positivity)
  unfold gap; linear_combination (1 / 4) * h

lemma gap_pos (k : ℕ) : 0 < gap k := by
  have h : √((k : ℝ) ^ 2 + 4 * k) < k + 2 := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith
  unfold gap; linarith

lemma gap_le_one (k : ℕ) : gap k ≤ 1 := by
  have h : (k : ℝ) ≤ √((k : ℝ) ^ 2 + 4 * k) :=
    Real.le_sqrt_of_sq_le (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  unfold gap; linarith

lemma gap_mul_le (k : ℕ) : gap k * (k + 1) ≤ 1 := by
  nlinarith [gap_eq k, gap_pos k, gap_le_one k]

lemma gap_three : gap 3 ≤ 0.2088 := by
  have h : (4.5824 : ℝ) ≤ √(((3 : ℕ) : ℝ) ^ 2 + 4 * ((3 : ℕ) : ℝ)) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  unfold gap; push_cast at h ⊢; linarith

lemma lt_gap {k : ℕ} {δ : ℝ} (h : δ < gap k) : 0 < δ ^ 2 - (k + 2) * δ + 1 := by
  have h1 := gap_eq k
  have h2 := gap_le_one k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have : δ ^ 2 - (k + 2) * δ + 1 = (gap k - δ) * (k + 2 - gap k - δ) := by
    linear_combination (1 : ℝ) * h1
  rw [this]; exact mul_pos (by linarith) (by linarith)

lemma sqrt_two_bounds : (1.4142 : ℝ) ≤ √2 ∧ √2 ≤ 1.4143 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), by rw [Real.sqrt_le_left (by norm_num)]; norm_num⟩

/-- the two-dimensional inequality for a clique and a set that is not a clique -/
lemma plane_ineq {k : ℕ} (hk : 3 ≤ k) {η m B t : ℝ} (hB : 0 < B) (ht : t ^ 2 ≤ m * B)
    (hηm : (η = 1 ∧ m = 1) ∨ (η = √2 - 1 ∧ m = 1 / 2)) (α β : ℝ) :
    gap k * (α ^ 2 * (k * (k + 1)) + β ^ 2 * B) ≤ (k * α - t * β) ^ 2 + η * (β ^ 2 * B) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have g0 := gap_pos k
  have g1 := gap_mul_le k
  have hc : gap k * (k + 1) * m ≤ (k - gap k * (k + 1)) * (η - gap k) := by
    obtain ⟨s1, s2⟩ := sqrt_two_bounds
    have g2 : gap k ≤ 1 / 4 := by nlinarith
    rcases hηm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · nlinarith
    · rcases hk.eq_or_lt with rfl | h4
      · have := gap_three; push_cast; nlinarith
      · have h4' : (4 : ℝ) ≤ k := by exact_mod_cast h4
        have g3 : gap k ≤ 1 / 5 := by nlinarith
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k - gap k * (k + 1) - 3)
          (by linarith : (0 : ℝ) ≤ √2 - 1 - gap k)]
  set g := gap k
  set c := (k : ℝ) - g * (k + 1) with hcdef
  have c0 : 0 < c := by rw [hcdef]; linarith
  have key : 0 ≤ c * ((k * α - t * β) ^ 2 + η * (β ^ 2 * B)
      - g * (α ^ 2 * (k * (k + 1)) + β ^ 2 * B)) := by
    have e : c * ((k * α - t * β) ^ 2 + η * (β ^ 2 * B)
        - g * (α ^ 2 * (k * (k + 1)) + β ^ 2 * B)) =
        k * (c * α - t * β) ^ 2 + β ^ 2 * (c * (η - g) * B - g * (k + 1) * t ^ 2) := by
      rw [hcdef]; ring
    rw [e]
    have : g * (k + 1) * t ^ 2 ≤ c * (η - g) * B := by
      calc g * (k + 1) * t ^ 2 ≤ g * (k + 1) * (m * B) := by gcongr
        _ = g * (k + 1) * m * B := by ring
        _ ≤ _ := by gcongr
    have h2 : 0 ≤ c * (η - g) * B - g * (k + 1) * t ^ 2 := by linarith
    positivity
  have := nonneg_of_mul_nonneg_right key c0
  linarith

/-! ### Test vectors -/

/-- the star vector: `m` at the centre, `-1` at the `m` leaves -/
def star (u : V) (N : Finset V) (v : V) : ℝ := if v = u then (N.card : ℝ) else if v ∈ N then -1 else 0

omit [Fintype V] in
lemma star_center (u : V) (N : Finset V) : star u N u = N.card := if_pos rfl
omit [Fintype V] in
lemma star_leaf {u : V} {N : Finset V} (hu : u ∉ N) {v : V} (hv : v ∈ N) : star u N v = -1 := by
  unfold star; rw [if_neg (by rintro rfl; exact hu hv), if_pos hv]
omit [Fintype V] in
lemma star_out {u : V} {N : Finset V} {v : V} (h1 : v ≠ u) (h2 : v ∉ N) : star u N v = 0 := by
  unfold star; rw [if_neg h1, if_neg h2]

lemma star_norm {u : V} {N : Finset V} (hu : u ∉ N) :
    ∑ v, star u N v ^ 2 = N.card * (N.card + 1) := by
  rw [← sum_subset (subset_univ (insert u N))]
  · rw [sum_insert hu, star_center, sum_congr rfl fun v hv => by rw [star_leaf hu hv]]
    simp; ring
  · intro v _ hv
    rw [mem_insert, not_or] at hv
    rw [star_out hv.1 hv.2]; norm_num

omit [Fintype V] in
lemma star_energy {P : Finset V} {u : V} {N : Finset V} (huP : u ∈ P) (hN : N ⊆ P) (hu : u ∉ N)
    (ha : ∀ w ∈ N, G.Adj u w) : 2 * ((N.card : ℝ) + 1) * (N.card * (N.card + 1)) ≤ EP G P (star u N) := by
  have hnn : ∀ p q, 0 ≤ adj G p q * (star u N p - star u N q) ^ 2 :=
    fun p q => mul_nonneg (adj_nonneg G p q) (sq_nonneg _)
  have h1 : ∑ q ∈ N, adj G u q * (star u N u - star u N q) ^ 2 = N.card * ((N.card : ℝ) + 1) ^ 2 := by
    rw [sum_congr rfl fun q hq => by rw [adj_one G (ha q hq), star_center, star_leaf hu hq]]
    simp
  have h2 : ∑ p ∈ N, adj G p u * (star u N p - star u N u) ^ 2 = N.card * ((N.card : ℝ) + 1) ^ 2 := by
    rw [sum_congr rfl fun q hq => by
      rw [adj_one G (ha q hq).symm, star_center, star_leaf hu hq]]
    simp; ring_nf; simp
  unfold EP
  have h3 : ∑ p ∈ insert u N, ∑ q ∈ P, adj G p q * (star u N p - star u N q) ^ 2 ≤
      ∑ p ∈ P, ∑ q ∈ P, adj G p q * (star u N p - star u N q) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (insert_subset huP hN) fun p _ _ => sum_nonneg fun q _ => hnn p q
  rw [sum_insert hu] at h3
  have h4 : ∑ q ∈ N, adj G u q * (star u N u - star u N q) ^ 2 ≤
      ∑ q ∈ P, adj G u q * (star u N u - star u N q) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hN fun q _ _ => hnn u q
  have h5 : ∑ p ∈ N, adj G p u * (star u N p - star u N u) ^ 2 ≤
      ∑ p ∈ N, ∑ q ∈ P, adj G p q * (star u N p - star u N q) ^ 2 :=
    sum_le_sum fun p _ => single_le_sum (fun q _ => hnn p q) huP
  rw [h1] at h4; rw [h2] at h5
  nlinarith

/-- a test vector on `P` with quotient at least `k + 1 + η` and no large entry -/
def Good (P : Finset V) (k : ℕ) (η m : ℝ) : Prop :=
  ∃ z : V → ℝ, (∀ v ∉ P, z v = 0) ∧ 0 < ∑ v, z v ^ 2 ∧ (∀ w, z w ^ 2 ≤ m * ∑ v, z v ^ 2) ∧
    2 * (k + 1 + η) * ∑ v, z v ^ 2 ≤ EP G P z

/-- a complete graph with `k + 1` vertices in `P` that is not adjacent to the rest of `P` -/
def Clq (P : Finset V) (k : ℕ) (C : Finset V) : Prop :=
  C ⊆ P ∧ C.card = k + 1 ∧ (∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) ∧
    ∀ v ∈ C, ∀ w ∈ P, G.Adj v w → w ∈ C

/-- the test vector on an induced path with three vertices -/
lemma path_good {P : Finset V} {k : ℕ} {u a b : V} (hu : u ∈ P) (ha : a ∈ P) (hb : b ∈ P)
    (hua : G.Adj u a) (hub : G.Adj u b) (hab : a ≠ b) (hnab : ¬ G.Adj a b)
    (du : k ≤ (P.filter (G.Adj u)).card) (da : k ≤ (P.filter (G.Adj a)).card)
    (db : k ≤ (P.filter (G.Adj b)).card) : Good G P k (√2 - 1) (1 / 2) := by
  have hau : a ≠ u := hua.ne'
  have hbu : b ≠ u := hub.ne'
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  set z : V → ℝ := fun v => (if v = u then √2 else 0) + (if v = a then -1 else 0)
    + (if v = b then -1 else 0) with hz
  have zu : z u = √2 := by simp [hz, hau.symm, hbu.symm]
  have za : z a = -1 := by simp [hz, hau, hab]
  have zb : z b = -1 := by simp [hz, hbu, hab.symm]
  have zo : ∀ v, v ≠ u → v ≠ a → v ≠ b → z v = 0 := fun v h1 h2 h3 => by simp [hz, h1, h2, h3]
  -- sums against `z`
  have hsum : ∀ (S : Finset V) (F : V → ℝ), u ∈ S → a ∈ S → b ∈ S → (∀ v, z v = 0 → F v = 0) →
      ∑ v ∈ S, F v = F u + F a + F b := by
    intro S F h1 h2 h3 hF
    rw [← sum_subset (s₁ := {u, a, b})]
    · rw [sum_insert (by simp [hau.symm, hbu.symm]), sum_insert (by simp [hab]), sum_singleton]; ring
    · intro v hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · intro v _ hv; simp only [mem_insert, mem_singleton, not_or] at hv
      exact hF v (zo v hv.1 hv.2.1 hv.2.2)
  have hnorm : ∑ v, z v ^ 2 = 4 := by
    rw [hsum univ (fun v => z v ^ 2) (mem_univ _) (mem_univ _) (mem_univ _)
      fun v h => by simp [h]]
    simp only [zu, za, zb]; nlinarith
  refine ⟨z, ?_, by rw [hnorm]; norm_num, ?_, ?_⟩
  · intro v hv
    exact zo v (by rintro rfl; exact hv hu) (by rintro rfl; exact hv ha) (by rintro rfl; exact hv hb)
  · intro w; rw [hnorm]
    by_cases h1 : w = u
    · rw [h1, zu]; nlinarith
    · by_cases h2 : w = a
      · rw [h2, za]; norm_num
      · by_cases h3 : w = b
        · rw [h3, zb]; norm_num
        · rw [zo w h1 h2 h3]; norm_num
  · have hdeg : ∀ p, ∑ q ∈ P, adj G p q = (P.filter (G.Adj p)).card := by
      intro p; unfold adj; rw [← sum_filter]; simp
    have hexp : EP G P z = 2 * ∑ p ∈ P, z p ^ 2 * ∑ q ∈ P, adj G p q
        - 2 * ∑ p ∈ P, z p * ∑ q ∈ P, adj G p q * z q := by
      have e1 : ∑ p ∈ P, ∑ q ∈ P, adj G p q * z q ^ 2 = ∑ p ∈ P, z p ^ 2 * ∑ q ∈ P, adj G p q := by
        rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun q _ => by rw [adj_symm]; ring
      have e2 : EP G P z = ∑ p ∈ P, z p ^ 2 * ∑ q ∈ P, adj G p q
          + ∑ p ∈ P, ∑ q ∈ P, adj G p q * z q ^ 2
          - 2 * ∑ p ∈ P, z p * ∑ q ∈ P, adj G p q * z q := by
        unfold EP
        rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun p _ => ?_
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun q _ => by ring
      rw [e2, e1]; ring
    have hin : ∀ p, ∑ q ∈ P, adj G p q * z q = adj G p u * √2 - adj G p a - adj G p b := by
      intro p
      rw [hsum P (fun q => adj G p q * z q) hu ha hb fun v h => by simp [h]]
      simp only [zu, za, zb]; ring
    rw [hexp, hsum P (fun p => z p ^ 2 * ∑ q ∈ P, adj G p q) hu ha hb fun v h => by simp [h],
      hsum P (fun p => z p * ∑ q ∈ P, adj G p q * z q) hu ha hb fun v h => by simp [h]]
    simp only [hin, hdeg, zu, za, zb, hnorm]
    rw [adj_zero G (G.loopless.irrefl u), adj_zero G (G.loopless.irrefl a),
      adj_zero G (G.loopless.irrefl b), adj_one G hua,
      adj_one G hub, adj_one G hua.symm, adj_one G hub.symm, adj_zero G hnab,
      adj_zero G fun h => hnab h.symm]
    have du' : (k : ℝ) ≤ (P.filter (G.Adj u)).card := by exact_mod_cast du
    have da' : (k : ℝ) ≤ (P.filter (G.Adj a)).card := by exact_mod_cast da
    have db' : (k : ℝ) ≤ (P.filter (G.Adj b)).card := by exact_mod_cast db
    have e3 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [e3]; nlinarith

omit [Fintype V] [DecidableEq V] in
lemma nbr_sum (P : Finset V) (u : V) (f : V → ℝ) :
    ∑ w ∈ P, adj G u w * f w = ∑ w ∈ P.filter (G.Adj u), f w := by
  rw [sum_filter]; exact sum_congr rfl fun w _ => by unfold adj; split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
lemma nbr_le (P : Finset V) (u : V) (f : V → ℝ) (M : ℝ) (h : ∀ w, f w ≤ M) :
    ∑ w ∈ P, adj G u w * f w ≤ (P.filter (G.Adj u)).card * M := by
  rw [nbr_sum, ← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun w _ => h w

/-! ### The positive part of an eigenvector -/

section side
variable {G} {y : V → ℝ} {lam : ℝ} (hy : ∀ v, ∑ w, adj G v w * y w = lam * y v)
include hy

omit [DecidableEq V] in
lemma sub_eig (v : V) : lam * y v ≤ ∑ w ∈ univ.filter (fun w => 0 < y w), adj G v w * y w := by
  rw [← hy v, ← sum_filter_add_sum_filter_not univ (fun w => 0 < y w)]
  have : ∑ w ∈ univ.filter (fun w => ¬ 0 < y w), adj G v w * y w ≤ 0 :=
    sum_nonpos fun w hw => mul_nonpos_of_nonneg_of_nonpos (adj_nonneg G v w)
      (not_lt.1 (mem_filter.1 hw).2)
  linarith

/-- a maximal positive entry has at least `k` neighbours with positive entries -/
lemma max_deg {k : ℕ} (hk : (k : ℝ) - 1 < lam) {u : V} (hu : 0 < y u) (hmax : ∀ v, y v ≤ y u) :
    k ≤ ((univ.filter fun w => 0 < y w).filter (G.Adj u)).card := by
  have h := sub_eig hy u
  have h2 : ∑ w ∈ univ.filter (fun w => 0 < y w), adj G u w * y w ≤
      ((univ.filter fun w => 0 < y w).filter (G.Adj u)).card * y u :=
    nbr_le G _ u y _ hmax
  have h3 : lam ≤ ((univ.filter fun w => 0 < y w).filter (G.Adj u)).card :=
    le_of_mul_le_mul_right (h.trans h2) hu
  have h4 : (k : ℝ) < ((univ.filter fun w => 0 < y w).filter (G.Adj u)).card + 1 := by linarith
  have h5 : k < ((univ.filter fun w => 0 < y w).filter (G.Adj u)).card + 1 := by exact_mod_cast h4
  omega

lemma side {k : ℕ} (hk3 : 3 ≤ k) (hk : (k : ℝ) - gap k < lam) {u : V} (hu : 0 < y u)
    (hmax : ∀ v, y v ≤ y u) :
    Good G (univ.filter fun w => 0 < y w) k 1 1 ∨
      Good G (univ.filter fun w => 0 < y w) k (√2 - 1) (1 / 2) ∨
      ∃ C, Clq G (univ.filter fun w => 0 < y w) k C := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  set P := univ.filter fun w => 0 < y w with hP
  have memP : ∀ {v}, v ∈ P ↔ 0 < y v := fun {v} => by simp [hP]
  have huP : u ∈ P := memP.2 hu
  have g1 := gap_le_one k
  have g0 := gap_pos k
  have hlam : 0 < lam := by linarith
  by_cases hbig : ∃ v ∈ P, k + 1 ≤ (P.filter (G.Adj v)).card
  · obtain ⟨v, hv, hd⟩ := hbig
    left
    set N := P.filter (G.Adj v) with hN
    have hvN : v ∉ N := fun h => G.loopless.irrefl v (mem_filter.1 h).2
    have hd' : (k : ℝ) + 1 ≤ N.card := by exact_mod_cast hd
    refine ⟨star v N, ?_, ?_, ?_, ?_⟩
    · intro w hw
      exact star_out (by rintro rfl; exact hw hv) fun h => hw (mem_filter.1 h).1
    · rw [star_norm hvN]; nlinarith
    · intro w; rw [star_norm hvN]; unfold star; split_ifs <;> nlinarith
    · rw [star_norm hvN]
      refine le_trans ?_ (star_energy G hv (filter_subset _ _) hvN fun w hw => (mem_filter.1 hw).2)
      have : 0 ≤ (N.card : ℝ) * (N.card + 1) := by positivity
      nlinarith
  push Not at hbig
  right
  set N := P.filter (G.Adj u) with hN
  have huN : u ∉ N := fun h => G.loopless.irrefl u (mem_filter.1 h).2
  have hNk : N.card = k := by
    have h1 := max_deg hy (by linarith : (k : ℝ) - 1 < lam) hu hmax
    have h2 := hbig u huP
    rw [← hP, ← hN] at h1; rw [← hN] at h2; omega
  -- the neighbours of `u` have full degree
  have hfull : ∀ w ∈ N, k ≤ (P.filter (G.Adj w)).card := by
    intro w hw
    by_contra hcon
    push Not at hcon
    have hsm : ((P.filter (G.Adj w)).card : ℝ) ≤ k - 1 := by
      have : (P.filter (G.Adj w)).card + 1 ≤ k := hcon
      have : (((P.filter (G.Adj w)).card + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast this
      push_cast at this; linarith
    have h1 : lam * y w ≤ (k - 1) * y u := by
      refine (sub_eig hy w).trans ?_
      calc ∑ x ∈ P, adj G w x * y x ≤ (P.filter (G.Adj w)).card * y u := nbr_le G _ w y _ hmax
        _ ≤ _ := mul_le_mul_of_nonneg_right hsm hu.le
    have h2 : lam * y u ≤ (k - 1) * y u + y w := by
      refine (sub_eig hy u).trans ?_
      have e : ∑ x ∈ P, adj G u x * y x = ∑ x ∈ N, y x := nbr_sum G P u y
      rw [e, ← sum_erase_add _ _ hw]
      have : ∑ x ∈ N.erase w, y x ≤ (k - 1) * y u := by
        refine (sum_le_sum fun x _ => hmax x).trans (le_of_eq ?_)
        rw [sum_const, card_erase_of_mem hw, hNk, nsmul_eq_mul, Nat.cast_sub (by omega)]; simp
      linarith
    have h3 : lam * lam ≤ (k - 1) * lam + (k - 1) := by
      refine le_of_mul_le_mul_right ?_ hu
      nlinarith
    have h4 := gap_eq k
    have h5 : 0 < lam - (k - gap k) := by linarith
    nlinarith [mul_pos h5 (by linarith : 0 < lam + (k - gap k) - (k - 1))]
  by_cases hclq : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → G.Adj a b
  · right
    refine ⟨insert u N, insert_subset huP (filter_subset _ _), by rw [card_insert_of_notMem huN, hNk],
      ?_, ?_⟩
    · intro a ha b hb hab
      rw [mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact (mem_filter.1 hb).2
      · exact (mem_filter.1 ha).2.symm
      · exact hclq a ha b hb hab
    · intro v hv w hw hvw
      rw [mem_insert] at hv
      rcases hv with rfl | hv
      · exact mem_insert_of_mem (mem_filter.2 ⟨hw, hvw⟩)
      · -- the k neighbours of v in the clique are all its neighbours
        have hsub : (insert u N).erase v ⊆ P.filter (G.Adj v) := by
          intro x hx
          rw [mem_erase, mem_insert] at hx
          rcases hx with ⟨h1, rfl | h2⟩
          · exact mem_filter.2 ⟨huP, (mem_filter.1 hv).2.symm⟩
          · exact mem_filter.2 ⟨(mem_filter.1 h2).1, hclq v hv x h2 h1.symm⟩
        have hle : (P.filter (G.Adj v)).card ≤ ((insert u N).erase v).card := by
          rw [card_erase_of_mem (mem_insert_of_mem hv), card_insert_of_notMem huN, hNk]
          have := hbig v (mem_filter.1 hv).1; omega
        have := eq_of_subset_of_card_le hsub hle
        have hw' : w ∈ (insert u N).erase v := by rw [this]; exact mem_filter.2 ⟨hw, hvw⟩
        exact (mem_erase.1 hw').2
  · left
    push Not at hclq
    obtain ⟨a, ha, b, hb, hab, hn⟩ := hclq
    exact path_good G huP (mem_filter.1 ha).1 (mem_filter.1 hb).1 (mem_filter.1 ha).2
      (mem_filter.1 hb).2 hab hn (by rw [← hN, hNk]) (hfull a ha) (hfull b hb)

/-- the eigenvector on a clique component: no entry is small, and the sum of the equations -/
lemma clique_sum {k : ℕ} (hlam : 0 < lam) {C : Finset V}
    (hC : Clq G (univ.filter fun w => 0 < y w) k C) {v0 w0 : V} (hv0 : v0 ∈ C) (hw0 : y w0 < 0)
    (hvw : G.Adj v0 w0) :
    0 < ∑ v ∈ C, y v ∧ (∀ v ∈ C, (lam + 1 - k) * ∑ x ∈ C, y x ≤ (lam + 1) * y v) ∧
      - y w0 ≤ (k - lam) * ∑ v ∈ C, y v := by
  obtain ⟨hCP, hcard, hadj, hclo⟩ := hC
  have hpos : ∀ v ∈ C, 0 < y v := fun v hv => (mem_filter.1 (hCP hv)).2
  set S := ∑ v ∈ C, y v with hS
  have hSpos : 0 < S := sum_pos hpos ⟨v0, hv0⟩
  -- inner and outer neighbours
  have hsplit : ∀ v ∈ C, lam * y v = (S - y v) + ∑ w ∈ Cᶜ, adj G v w * y w := by
    intro v hv
    rw [← hy v, ← sum_add_sum_compl C]
    congr 1
    rw [hS, ← sum_erase_add _ _ hv, ← sum_erase_add _ _ hv, adj_zero G (G.loopless.irrefl v)]
    rw [sum_congr rfl fun x hx => by
      rw [adj_one G (hadj v hv x (mem_erase.1 hx).2 (mem_erase.1 hx).1.symm), one_mul]]
    ring
  have hout : ∀ v ∈ C, ∀ w ∈ Cᶜ, adj G v w * y w ≤ 0 := by
    intro v hv w hw
    by_cases h : G.Adj v w
    · have : ¬ 0 < y w := fun h0 =>
        (mem_compl.1 hw) (hclo v hv w (mem_filter.2 ⟨mem_univ _, h0⟩) h)
      rw [adj_one G h, one_mul]; exact not_lt.1 this
    · rw [adj_zero G h, zero_mul]
  have hup : ∀ v ∈ C, (lam + 1) * y v ≤ S := by
    intro v hv
    have := hsplit v hv; have := sum_nonpos (hout v hv); linarith
  refine ⟨hSpos, ?_, ?_⟩
  · intro v hv
    have h1 : ∑ x ∈ C.erase v, (lam + 1) * y x ≤ k * S := by
      refine (sum_le_sum fun x hx => hup x (mem_erase.1 hx).2).trans (le_of_eq ?_)
      rw [sum_const, card_erase_of_mem hv, hcard, nsmul_eq_mul]; simp
    rw [← mul_sum] at h1
    have h2 : S = ∑ x ∈ C.erase v, y x + y v := (sum_erase_add _ _ hv).symm
    have h3 : (lam + 1) * S = (lam + 1) * ∑ x ∈ C.erase v, y x + (lam + 1) * y v := by
      rw [← mul_add, ← h2]
    linarith
  · have h1 : lam * S = (k * S) + ∑ v ∈ C, ∑ w ∈ Cᶜ, adj G v w * y w := by
      rw [hS, mul_sum, sum_congr rfl hsplit, sum_add_distrib, sum_sub_distrib, sum_const, hcard,
        nsmul_eq_mul, ← hS]
      push_cast; ring
    have hw0C : w0 ∈ Cᶜ := mem_compl.2 fun h => by linarith [hpos w0 h]
    have h2 : ∑ v ∈ C, ∑ w ∈ Cᶜ, adj G v w * y w ≤ y w0 := by
      rw [← sum_erase_add _ _ hv0, ← sum_erase_add _ _ hw0C, adj_one G hvw, one_mul]
      have e1 := sum_nonpos fun v (hv : v ∈ C.erase v0) =>
        sum_nonpos (hout v (mem_erase.1 hv).2)
      have e2 := sum_nonpos fun w (hw : w ∈ Cᶜ.erase w0) => hout v0 hv0 w (mem_erase.1 hw).2
      linarith
    linarith
end side

/-! ### Spectral facts for symmetric matrices given by an orthonormal eigenbasis -/

section basis
variable {e : V → V → ℝ} (orth : ∀ i j, ∑ v, e i v * e j v = if i = j then 1 else 0)
include orth

lemma expand (x : V → ℝ) (v : V) : ∑ i, (∑ u, x u * e i u) * e i v = x v := by
  set A : Matrix V V ℝ := Matrix.of e with hA
  have h1 : A * A.transpose = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; exact orth i j
  have h2 : A.transpose * A = 1 := mul_eq_one_comm.1 h1
  have h3 : ∀ u v, ∑ i, e i u * e i v = if u = v then 1 else 0 := by
    intro u v
    have := congrFun (congrFun h2 u) v
    rw [Matrix.mul_apply, Matrix.one_apply] at this; exact this
  calc _ = ∑ u, x u * ∑ i, e i u * e i v := by
        simp only [sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_congr rfl fun i _ => by ring
    _ = _ := by simp [h3]

lemma parseval (x : V → ℝ) : ∑ v, x v ^ 2 = ∑ i, (∑ u, x u * e i u) ^ 2 := by
  calc _ = ∑ v, x v * ∑ i, (∑ u, x u * e i u) * e i v :=
        sum_congr rfl fun v _ => by rw [expand orth]; ring
    _ = ∑ i, (∑ u, x u * e i u) * ∑ v, x v * e i v := by
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by ring
    _ = _ := sum_congr rfl fun i _ => by ring

/-- the matrix `M`, given by `x ↦ ∑ u, M v u * x u`, in the eigenbasis -/
lemma apply_basis {M : V → V → ℝ} {th : V → ℝ} (eig : ∀ i v, ∑ u, M v u * e i u = th i * e i v)
    (x : V → ℝ) (v : V) : ∑ u, M v u * x u = ∑ i, th i * (∑ u, x u * e i u) * e i v := by
  calc _ = ∑ u, M v u * ∑ i, (∑ u, x u * e i u) * e i u :=
        sum_congr rfl fun u _ => by rw [expand orth]
    _ = ∑ i, (∑ u, x u * e i u) * ∑ u, M v u * e i u := by
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun u _ => by ring
    _ = _ := sum_congr rfl fun i _ => by rw [eig]; ring

lemma quad_basis {M : V → V → ℝ} {th : V → ℝ} (eig : ∀ i v, ∑ u, M v u * e i u = th i * e i v)
    (x : V → ℝ) : ∑ v, x v * ∑ u, M v u * x u = ∑ i, th i * (∑ u, x u * e i u) ^ 2 := by
  have h : ∀ v ∈ univ, x v * ∑ u, M v u * x u =
      ∑ i, x v * (th i * (∑ u, x u * e i u) * e i v) := fun v _ => by
    rw [apply_basis orth eig x, mul_sum]
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  calc _ = ∑ v, th i * (∑ u, x u * e i u) * (x v * e i v) :=
        sum_congr rfl fun v _ => by ring
    _ = th i * (∑ u, x u * e i u) * ∑ v, x v * e i v := (mul_sum _ _ _).symm
    _ = _ := by ring

/-- Courant–Fischer for a plane: `f` and `z` are orthogonal, and the energy on their span is at
least `c` times the square of the norm. Then all but one Laplacian eigenvalues cannot be below
`c`. -/
lemma courant {th : V → ℝ} (eig : ∀ i v, ∑ u, adj G v u * (e i v - e i u) = th i * e i v)
    {j0 : V} {mu c : ℝ} (hmu : ∀ j, j ≠ j0 → th j ≤ mu) {f z : V → ℝ}
    (hfz : ∑ v, f v * z v = 0) (hf : 0 < ∑ v, f v ^ 2) (hz : 0 < ∑ v, z v ^ 2)
    (H : ∀ α β : ℝ, 2 * c * (α ^ 2 * ∑ v, f v ^ 2 + β ^ 2 * ∑ v, z v ^ 2) ≤
      EP G univ fun v => α * f v + β * z v) : c ≤ mu := by
  obtain ⟨α, β, hne, h0⟩ : ∃ α β : ℝ, 0 < α ^ 2 * ∑ v, f v ^ 2 + β ^ 2 * ∑ v, z v ^ 2 ∧
      ∑ u, (α * f u + β * z u) * e j0 u = 0 := by
    have hlin : ∀ α β : ℝ, ∑ u, (α * f u + β * z u) * e j0 u =
        α * ∑ u, f u * e j0 u + β * ∑ u, z u * e j0 u := by
      intro α β; rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => by ring
    by_cases h : ∑ u, f u * e j0 u = 0
    · exact ⟨1, 0, by simpa using hf, by rw [hlin, h]; ring⟩
    · refine ⟨∑ u, z u * e j0 u, -∑ u, f u * e j0 u, ?_, by rw [hlin]; ring⟩
      have : 0 < (-∑ u, f u * e j0 u) ^ 2 := by rw [neg_sq]; positivity
      have h1 := mul_pos this hz
      have h2 : 0 ≤ (∑ u, z u * e j0 u) ^ 2 * ∑ v, f v ^ 2 := by positivity
      linarith
  set x : V → ℝ := fun v => α * f v + β * z v with hx
  have hnorm : ∑ v, x v ^ 2 = α ^ 2 * ∑ v, f v ^ 2 + β ^ 2 * ∑ v, z v ^ 2 := by
    have : ∑ v, x v ^ 2 = α ^ 2 * ∑ v, f v ^ 2 + β ^ 2 * ∑ v, z v ^ 2
        + 2 * α * β * ∑ v, f v * z v := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => by simp only [hx]; ring
    rw [this, hfz]; ring
  -- the energy in the eigenbasis
  have hE : EP G univ x = 2 * ∑ i, th i * (∑ u, x u * e i u) ^ 2 := by
    have eig' : ∀ i v, ∑ u, (if u = v then ∑ q, adj G v q else 0) * e i u
        - ∑ u, adj G v u * e i u = th i * e i v := by
      intro i v
      rw [← eig i v]
      simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, mul_sub, sum_sub_distrib]
      rw [sum_mul]
    have q := quad_basis orth (M := fun v u => (if u = v then ∑ q, adj G v q else 0) - adj G v u)
      (th := th) (fun i v => by
        rw [← eig' i v, ← sum_sub_distrib]; exact sum_congr rfl fun u _ => by ring) x
    rw [← q]
    have e1 : ∀ v, ∑ u, ((if u = v then ∑ q, adj G v q else 0) - adj G v u) * x u =
        ∑ u, adj G v u * (x v - x u) := by
      intro v
      simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
        mul_sub, sum_mul]
    simp only [e1]
    have e2 : ∑ v, x v * ∑ u, adj G v u * (x v - x u) =
        ∑ v, ∑ u, adj G v u * (x u * (x u - x v)) := by
      simp only [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by rw [adj_symm]; ring
    rw [two_mul]; nth_rw 1 [e2]
    unfold EP
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by ring
  have hle : EP G univ x ≤ 2 * (mu * ∑ v, x v ^ 2) := by
    rw [hE, parseval orth x, mul_sum (a := mu)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num)
    by_cases hi : i = j0
    · rw [hi, show ∑ u, x u * e j0 u = 0 from h0]; simp
    · exact mul_le_mul_of_nonneg_right (hmu i hi) (sq_nonneg _)
  have := H α β
  rw [hnorm] at hle
  refine le_of_mul_le_mul_right ?_ hne
  linarith

/-- Perron: the absolute value of an eigenvector for the largest eigenvalue is one, too. -/
lemma perron_abs {th : V → ℝ} (eig : ∀ i v, ∑ u, adj G v u * e i u = th i * e i v) {rho : ℝ}
    (hmax : ∀ i, th i ≤ rho) {x : V → ℝ} (hx : ∀ v, ∑ u, adj G v u * x u = rho * x v) (v : V) :
    ∑ u, adj G v u * |x u| = rho * |x v| := by
  have h1 : rho * ∑ v, |x v| ^ 2 ≤ ∑ v, |x v| * ∑ u, adj G v u * |x u| := by
    calc rho * ∑ v, |x v| ^ 2 = ∑ v, x v * ∑ u, adj G v u * x u := by
          rw [mul_sum]; exact sum_congr rfl fun v _ => by rw [hx, sq_abs]; ring
      _ ≤ _ := by
          refine sum_le_sum fun v _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_le_sum fun u _ => ?_
          calc x v * (adj G v u * x u) = adj G v u * (x v * x u) := by ring
            _ ≤ adj G v u * |x v * x u| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) (adj_nonneg G v u)
            _ = _ := by rw [abs_mul]; ring
  rw [quad_basis orth eig, parseval orth, mul_sum] at h1
  have h2 : ∀ i ∈ univ, 0 ≤ rho * (∑ u, |x u| * e i u) ^ 2 - th i * (∑ u, |x u| * e i u) ^ 2 := by
    intro i _; rw [← sub_mul]; exact mul_nonneg (sub_nonneg.2 (hmax i)) (sq_nonneg _)
  have h3 : ∑ i, (rho * (∑ u, |x u| * e i u) ^ 2 - th i * (∑ u, |x u| * e i u) ^ 2) = 0 := by
    refine le_antisymm ?_ (sum_nonneg h2)
    rw [sum_sub_distrib]; linarith
  have h4 := (sum_eq_zero_iff_of_nonneg h2).1 h3
  rw [apply_basis orth eig, ← expand orth (fun v => |x v|) v, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h5 := h4 i hi
  rw [← sub_mul] at h5
  rcases mul_eq_zero.1 h5 with h6 | h6
  · rw [show th i = rho by linarith]; ring
  · rw [pow_eq_zero_iff (by norm_num)] at h6; rw [h6]; ring
end basis

omit [DecidableEq V] in
/-- a nonnegative eigenvector of the adjacency matrix of a connected graph with a zero entry is 0 -/
lemma zero_of_zero (hG : G.Connected) {x : V → ℝ} {rho : ℝ} (h0 : ∀ v, 0 ≤ x v)
    (hx : ∀ v, ∑ u, adj G v u * x u = rho * x v) {v : V} (hv : x v = 0) (w : V) : x w = 0 := by
  have step : ∀ a b, G.Adj a b → x a = 0 → x b = 0 := by
    intro a b hab ha
    have h1 := hx a
    rw [ha, mul_zero] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (adj_nonneg G a u) (h0 u)).1 h1 b
      (mem_univ _)
    rwa [adj_one G hab, one_mul] at h2
  obtain ⟨p⟩ := hG.preconnected v w
  induction p with
  | nil => exact hv
  | cons hab _ ih => exact ih (step _ _ hab hv)

/-- eigenvectors that are orthogonal to one for the largest eigenvalue have a negative entry -/
lemma exists_neg (hG : G.Connected) {e : V → V → ℝ} {th : V → ℝ}
    (orth : ∀ i j, ∑ v, e i v * e j v = if i = j then 1 else 0)
    (eig : ∀ i v, ∑ u, adj G v u * e i u = th i * e i v) {m : V} (hm : ∀ i, th i ≤ th m)
    {y : V → ℝ} {lam : ℝ} (hy : ∀ v, ∑ u, adj G v u * y u = lam * y v)
    (hn : ∑ v, y v ^ 2 = 1) (hym : ∑ v, e m v * y v = 0) : ∃ v, y v < 0 := by
  by_contra hcon
  push Not at hcon
  have hmm : ∑ v, e m v * e m v = 1 := by rw [orth, if_pos rfl]
  have hpos : ∀ v, 0 < y v := by
    intro v
    refine lt_of_le_of_ne (hcon v) fun h => ?_
    have := zero_of_zero G hG hcon hy h.symm
    rw [sum_eq_zero fun v _ => by rw [this v]; norm_num] at hn; norm_num at hn
  have hp := perron_abs G orth eig hm (eig m)
  have hsym : (th m - lam) * ∑ v, y v * |e m v| = 0 := by
    have e1 : ∑ v, y v * ∑ u, adj G v u * |e m u| = ∑ v, |e m v| * ∑ u, adj G v u * y u := by
      simp only [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by rw [adj_symm]; ring
    simp only [hp, hy] at e1
    rw [mul_sum]
    have e2 : ∑ v, (y v * (th m * |e m v|) - |e m v| * (lam * y v)) = 0 := by
      rw [sum_sub_distrib, e1, sub_self]
    rw [← e2]; exact sum_congr rfl fun v _ => by ring
  have hpp : 0 < ∑ v, y v * |e m v| := by
    refine lt_of_le_of_ne (sum_nonneg fun v _ => mul_nonneg (hcon v) (abs_nonneg _)) fun h => ?_
    have h1 := (sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (hcon v) (abs_nonneg _)).1 h.symm
    rw [sum_eq_zero fun v hv => by
      have := (mul_eq_zero.1 (h1 v hv)).resolve_left (hpos v).ne'
      rw [abs_eq_zero.1 this, mul_zero]] at hmm
    norm_num at hmm
  have hlam : th m = lam := by
    have := (mul_eq_zero.1 hsym).resolve_right hpp.ne'; linarith
  obtain ⟨x0⟩ := hG.nonempty
  set t := e m x0 / y x0 with ht
  set z : V → ℝ := fun v => e m v - t * y v with hz
  have hz0 : z x0 = 0 := by simp only [hz, ht]; field_simp [(hpos x0).ne']; ring
  have hzA : ∀ v, ∑ u, adj G v u * z u = th m * z v := by
    intro v
    have : ∑ u, adj G v u * z u = ∑ u, adj G v u * e m u - t * ∑ u, adj G v u * y u := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun u _ => by simp only [hz]; ring
    rw [this, eig, hy, hlam]; simp only [hz]; ring
  have hzz := zero_of_zero G hG (fun v => abs_nonneg (z v)) (perron_abs G orth eig hm hzA)
    (by rw [hz0, abs_zero] : |z x0| = 0)
  have hem : ∀ v, e m v = t * y v := fun v => by
    have := abs_eq_zero.1 (hzz v); simp only [hz] at this; linarith
  have ht0 : t = 0 := by
    have : ∑ v, e m v * y v = t * ∑ v, y v ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun v _ => by rw [hem]; ring
    rw [hym, hn] at this; linarith
  rw [sum_eq_zero fun v _ => by rw [hem v, ht0]; ring] at hmm
  norm_num at hmm

/-! ### The theorem -/

/-- the energy of `α f + β z` with some extra edges -/
lemma energy_split {P P' : Finset V} (hd : Disjoint P P') {f z : V → ℝ} (hf : ∀ v ∉ P, f v = 0)
    (hz : ∀ v ∉ P', z v = 0) (α β : ℝ) (T : Finset (V × V))
    (hT : ∀ e ∈ T, ¬ (e.1 ∈ P ∧ e.2 ∈ P) ∧ ¬ (e.1 ∈ P' ∧ e.2 ∈ P')) :
    α ^ 2 * EP G P f + β ^ 2 * EP G P' z +
      ∑ e ∈ T, adj G e.1 e.2 * ((α * f e.1 + β * z e.1) - (α * f e.2 + β * z e.2)) ^ 2 ≤
      EP G univ fun v => α * f v + β * z v := by
  set F : V × V → ℝ := fun e =>
    adj G e.1 e.2 * ((α * f e.1 + β * z e.1) - (α * f e.2 + β * z e.2)) ^ 2 with hF
  have hF0 : ∀ e, 0 ≤ F e := fun e => mul_nonneg (adj_nonneg G _ _) (sq_nonneg _)
  have h1 : α ^ 2 * EP G P f = ∑ e ∈ P ×ˢ P, F e := by
    unfold EP; rw [sum_product, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [mul_sum]; refine sum_congr rfl fun q hq => ?_
    simp only [hF]
    rw [hz p (disjoint_left.1 hd hp), hz q (disjoint_left.1 hd hq)]; ring
  have h2 : β ^ 2 * EP G P' z = ∑ e ∈ P' ×ˢ P', F e := by
    unfold EP; rw [sum_product, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [mul_sum]; refine sum_congr rfl fun q hq => ?_
    simp only [hF]
    rw [hf p (disjoint_right.1 hd hp), hf q (disjoint_right.1 hd hq)]; ring
  have h3 : EP G univ (fun v => α * f v + β * z v) = ∑ e, F e := by
    unfold EP; rw [← univ_product_univ, sum_product]
  have d1 : Disjoint (P ×ˢ P) (P' ×ˢ P') := by
    rw [disjoint_left]; rintro ⟨p, q⟩ h h'
    rw [mem_product] at h h'; exact disjoint_left.1 hd h.1 h'.1
  have d2 : Disjoint ((P ×ˢ P) ∪ (P' ×ˢ P')) T := by
    rw [disjoint_left]; intro e h h'
    rw [mem_union, mem_product, mem_product] at h
    rcases h with h | h
    · exact (hT e h').1 h
    · exact (hT e h').2 h
  rw [h1, h2, h3, ← sum_union d1, ← sum_union d2]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => hF0 e

omit [Fintype V] in
lemma exists_exit (hG : G.Connected) {C : Finset V} {a b : V} (ha : a ∈ C) (hb : b ∉ C) :
    ∃ v ∈ C, ∃ w ∉ C, G.Adj v w := by
  obtain ⟨p⟩ := hG.preconnected a b
  obtain ⟨d, _, h1, h2⟩ := p.exists_boundary_dart (C : Set V) (by exact_mod_cast ha)
    (by exact_mod_cast hb)
  exact ⟨d.fst, by exact_mod_cast h1, d.snd, by exact_mod_cast h2, d.adj⟩

omit [Fintype V] in
/-- the star vector of a clique -/
lemma clq_star {P C : Finset V} {k : ℕ} (hC : Clq G P k C) {v : V} (hv : v ∈ C) :
    (C.erase v).card = k ∧ 2 * ((k : ℝ) + 1) * (k * (k + 1)) ≤ EP G P (star v (C.erase v)) := by
  have hc : (C.erase v).card = k := by rw [card_erase_of_mem hv, hC.2.1]; simp
  refine ⟨hc, ?_⟩
  have := star_energy G (hC.1 hv) ((erase_subset _ _).trans hC.1) (notMem_erase v C)
    fun w hw => hC.2.2.1 v hv w (mem_erase.1 hw).2 (mem_erase.1 hw).1.symm
  rwa [hc] at this

/-- a clique on one side, and no clique on the other side -/
lemma clique_good (hG : G.Connected) {e : V → V → ℝ} {th : V → ℝ}
    (orth : ∀ i j, ∑ v, e i v * e j v = if i = j then 1 else 0)
    (eig : ∀ i v, ∑ u, adj G v u * (e i v - e i u) = th i * e i v)
    {j0 : V} {mu : ℝ} (hmu : ∀ j, j ≠ j0 → th j ≤ mu) {P P' C : Finset V} (hd : Disjoint P P')
    {k : ℕ} (hk : 3 ≤ k) (hC : Clq G P k C) {η m : ℝ} (hg : Good G P' k η m)
    (hηm : (η = 1 ∧ m = 1) ∨ (η = √2 - 1 ∧ m = 1 / 2)) : k + 1 + gap k ≤ mu := by
  obtain ⟨z, hz0, hzpos, hzm, hzE⟩ := hg
  have hCne : C.Nonempty := card_pos.1 (by rw [hC.2.1]; omega)
  obtain ⟨a, ha⟩ := hCne
  have hb : ∃ b, z b ≠ 0 := by
    by_contra hcon; push Not at hcon
    rw [sum_eq_zero fun v _ => by rw [hcon v]; norm_num] at hzpos; exact lt_irrefl _ hzpos
  obtain ⟨b, hb⟩ := hb
  have hbP' : b ∈ P' := by by_contra h; exact hb (hz0 b h)
  obtain ⟨v, hv, w, hw, hvw⟩ := exists_exit G hG ha fun h => disjoint_left.1 hd (hC.1 h) hbP'
  have hvP := hC.1 hv
  have hwP : w ∉ P := fun h => hw (hC.2.2.2 v hv w h hvw)
  have hvP' : v ∉ P' := disjoint_left.1 hd hvP
  obtain ⟨hcard, hE⟩ := clq_star G hC hv
  set f := star v (C.erase v) with hf
  have hf0 : ∀ x ∉ P, f x = 0 := fun x hx =>
    star_out (by rintro rfl; exact hx hvP) fun h => hx (hC.1 (mem_erase.1 h).2)
  have hfn : ∑ x, f x ^ 2 = k * (k + 1) := by rw [hf, star_norm (notMem_erase v C), hcard]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  refine courant G orth eig hmu (f := f) (z := z) ?_ (by rw [hfn]; positivity) hzpos ?_
  · refine sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ P
    · rw [hz0 x (disjoint_left.1 hd hx), mul_zero]
    · rw [hf0 x hx, zero_mul]
  · intro α β
    refine le_trans ?_ (energy_split G hd hf0 hz0 α β {(v, w), (w, v)} ?_)
    · rw [sum_pair (by rintro h; exact hwP ((Prod.mk.inj h).1 ▸ hvP))]
      have fv : f v = k := by rw [hf, star_center, hcard]
      simp only [adj_one G hvw, adj_one G hvw.symm, fv, hf0 w hwP, hz0 v hvP', hfn]
      have h1 := plane_ineq hk hzpos (hzm w) hηm α β
      have h2 := mul_le_mul_of_nonneg_left hE (sq_nonneg α)
      have h3 := mul_le_mul_of_nonneg_left hzE (sq_nonneg β)
      nlinarith
    · intro e he
      rw [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact ⟨fun h => hwP h.2, fun h => hvP' h.1⟩
      · exact ⟨fun h => hwP h.1, fun h => hvP' h.2⟩

/-- **The sharp gap.** Let `G` be a connected simple graph. Let `a` be an orthonormal eigenbasis of
the adjacency matrix with eigenvalues `al`, and `b` one of the Laplacian with eigenvalues `be`.
Let `al i1 ≤ al i0` with `i0 ≠ i1`, so that `al i1` is at most the second largest adjacency
eigenvalue, and let `mu` be at least all `be j` with `j ≠ j0`, so that `mu` is at least the second
largest Laplacian eigenvalue. If `al i1 > 2`, then with `k = ⌈al i1⌉`
`mu ≥ al i1 + 1 + (k + 2 - √(k ^ 2 + 4 k)) / 2`. -/
theorem second_eigenvalue_gap (hG : G.Connected)
    (a : V → V → ℝ) (al : V → ℝ) (aorth : ∀ i j, ∑ v, a i v * a j v = if i = j then 1 else 0)
    (aeig : ∀ i v, ∑ u, adj G v u * a i u = al i * a i v)
    (b : V → V → ℝ) (be : V → ℝ) (borth : ∀ i j, ∑ v, b i v * b j v = if i = j then 1 else 0)
    (beig : ∀ i v, ∑ u, adj G v u * (b i v - b i u) = be i * b i v)
    {i0 i1 : V} (hi : i0 ≠ i1) (hal : al i1 ≤ al i0) {j0 : V} {mu : ℝ}
    (hmu : ∀ j, j ≠ j0 → be j ≤ mu) (h2 : 2 < al i1) :
    al i1 + 1 + gap ⌈al i1⌉₊ ≤ mu := by
  haveI : Nonempty V := hG.nonempty
  set lam := al i1 with hlamdef
  obtain ⟨m, hm⟩ := Finite.exists_max al
  -- an eigenvector for `lam` that is orthogonal to the top one
  obtain ⟨i, him, hilam⟩ : ∃ i, i ≠ m ∧ al i = lam := by
    by_cases h : i1 = m
    · refine ⟨i0, fun h' => hi (h'.trans h.symm), le_antisymm ?_ hal⟩
      rw [hlamdef, h]; exact hm i0
    · exact ⟨i1, h, rfl⟩
  set y := a i with hydef
  have hy : ∀ v, ∑ u, adj G v u * y u = lam * y v := fun v => by rw [← hilam]; exact aeig i v
  have hy' : ∀ v, ∑ u, adj G v u * (-y u) = lam * (-y v) := fun v => by
    simp only [mul_neg, sum_neg_distrib, hy v]
  have hyn : ∑ v, y v ^ 2 = 1 := by
    have := aorth i i; rw [if_pos rfl] at this; rw [← this]
    exact sum_congr rfl fun v _ => by rw [sq]
  have hym : ∑ v, a m v * y v = 0 := by rw [aorth, if_neg him.symm]
  obtain ⟨vn, hvn⟩ := exists_neg G hG aorth aeig hm hy hyn hym
  obtain ⟨vp, hvp⟩ := exists_neg G hG aorth aeig hm (y := fun v => -y v) hy'
    (by simpa using hyn) (by simpa using hym)
  obtain ⟨u, hu⟩ := Finite.exists_max y
  obtain ⟨u', hu'⟩ := Finite.exists_max fun v => -y v
  have hu0 : 0 < y u := lt_of_lt_of_le (by linarith) (hu vp)
  have hu0' : 0 < -y u' := lt_of_lt_of_le (by linarith : 0 < -y vn) (hu' vn)
  set P := univ.filter fun w => 0 < y w with hP
  set P' := univ.filter fun w => 0 < -y w with hP'
  have hd : Disjoint P P' := by
    rw [disjoint_left]; intro v h h'
    have h1 := (mem_filter.1 h).2; have h2 := (mem_filter.1 h').2; linarith
  -- the number k
  set k := ⌈lam⌉₊ with hkdef
  have hlk : lam ≤ k := Nat.le_ceil lam
  have hkl : (k : ℝ) < lam + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk : 3 ≤ k := by
    have : (2 : ℝ) < k := by linarith
    exact_mod_cast this
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have g0 := gap_pos k
  have g1 := gap_le_one k
  have g2 := gap_mul_le k
  -- two vectors with disjoint supports and good quotients
  have two : ∀ (f z : V → ℝ) (c : ℝ), (∀ v ∉ P, f v = 0) → (∀ v ∉ P', z v = 0) →
      0 < ∑ v, f v ^ 2 → 0 < ∑ v, z v ^ 2 → 2 * c * ∑ v, f v ^ 2 ≤ EP G P f →
      2 * c * ∑ v, z v ^ 2 ≤ EP G P' z → c ≤ mu := by
    intro f z c hf hz hfp hzp hfE hzE
    refine courant G borth beig hmu (f := f) (z := z) ?_ hfp hzp ?_
    · refine sum_eq_zero fun x _ => ?_
      by_cases hx : x ∈ P
      · rw [hz x (disjoint_left.1 hd hx), mul_zero]
      · rw [hf x hx, zero_mul]
    · intro α β
      refine le_trans ?_ (energy_split G hd hf hz α β ∅ (by simp))
      rw [sum_empty, add_zero]
      have h2 := mul_le_mul_of_nonneg_left hfE (sq_nonneg α)
      have h3 := mul_le_mul_of_nonneg_left hzE (sq_nonneg β)
      nlinarith
  rcases le_or_gt lam (k - gap k) with hsmall | hbig
  · -- two stars
    have d1 := max_deg hy (by linarith : (k : ℝ) - 1 < lam) hu0 hu
    have d2 := max_deg hy' (by linarith : (k : ℝ) - 1 < lam) hu0' hu'
    rw [← hP] at d1; rw [← hP'] at d2
    have st : ∀ (Q : Finset V) (q : V), q ∈ Q → k ≤ (Q.filter (G.Adj q)).card →
        (∀ v ∉ Q, star q (Q.filter (G.Adj q)) v = 0) ∧
        0 < ∑ v, star q (Q.filter (G.Adj q)) v ^ 2 ∧
        2 * ((k : ℝ) + 1) * ∑ v, star q (Q.filter (G.Adj q)) v ^ 2 ≤
          EP G Q (star q (Q.filter (G.Adj q))) := by
      intro Q q hq hc
      have hc' : (k : ℝ) ≤ (Q.filter (G.Adj q)).card := by exact_mod_cast hc
      have hn : q ∉ Q.filter (G.Adj q) := fun h => G.loopless.irrefl q (mem_filter.1 h).2
      refine ⟨fun v hv => star_out (by rintro rfl; exact hv hq) fun h => hv (mem_filter.1 h).1, ?_, ?_⟩
      · rw [star_norm hn]; nlinarith
      · rw [star_norm hn]
        refine le_trans ?_ (star_energy G hq (filter_subset _ _) hn fun w hw => (mem_filter.1 hw).2)
        gcongr
    obtain ⟨a1, a2, a3⟩ := st P u (mem_filter.2 ⟨mem_univ _, hu0⟩) d1
    obtain ⟨b1, b2, b3⟩ := st P' u' (mem_filter.2 ⟨mem_univ _, hu0'⟩) d2
    have := two _ _ _ a1 b1 a2 b2 a3 b3
    linarith
  · suffices h : (k : ℝ) + 1 + gap k ≤ mu by linarith
    have s1 := side hy hk hbig hu0 hu
    have s2 := side hy' hk hbig hu0' hu'
    rw [← hP] at s1; rw [← hP'] at s2
    obtain ⟨q1, q2⟩ := sqrt_two_bounds
    have g3 : gap k ≤ 1 / 4 := by nlinarith
    -- both sides good
    have gg : ∀ {η m η' m' : ℝ}, Good G P k η m → Good G P' k η' m' → 1 / 4 ≤ η → 1 / 4 ≤ η' →
        (k : ℝ) + 1 + gap k ≤ mu := by
      rintro η m η' m' ⟨f, f0, f1, _, f3⟩ ⟨z, z0, z1, _, z3⟩ h h'
      refine two f z _ f0 z0 f1 z1 (le_trans ?_ f3) (le_trans ?_ z3)
      · gcongr; linarith
      · gcongr; linarith
    have c1 : (1 : ℝ) = 1 ∧ (1 : ℝ) = 1 ∨ (1 : ℝ) = √2 - 1 ∧ (1 : ℝ) = 1 / 2 := Or.inl ⟨rfl, rfl⟩
    have c2 : (√2 - 1 : ℝ) = 1 ∧ (1 / 2 : ℝ) = 1 ∨ (√2 - 1 : ℝ) = √2 - 1 ∧ (1 / 2 : ℝ) = 1 / 2 :=
      Or.inr ⟨rfl, rfl⟩
    rcases s1 with s1 | s1 | ⟨C, hC⟩ <;> rcases s2 with s2 | s2 | ⟨C', hC'⟩
    · exact gg s1 s2 (by linarith) (by linarith)
    · exact gg s1 s2 (by linarith) (by linarith)
    · exact clique_good G hG borth beig hmu hd.symm hk hC' s1 c1
    · exact gg s1 s2 (by linarith) (by linarith)
    · exact gg s1 s2 (by linarith) (by linarith)
    · exact clique_good G hG borth beig hmu hd.symm hk hC' s1 c2
    · exact clique_good G hG borth beig hmu hd hk hC s2 c1
    · exact clique_good G hG borth beig hmu hd hk hC s2 c2
    · -- two cliques
      have hCC : ∀ v ∈ C, ∀ w ∈ C', ¬ G.Adj v w := by
        intro v hv w hw hvw
        have yw : 0 < -y w := (mem_filter.1 (hC'.1 hw)).2
        have yv : 0 < y v := (mem_filter.1 (hC.1 hv)).2
        obtain ⟨S1, S2, S3⟩ := clique_sum hy (by linarith) hC hv (by linarith : y w < 0) hvw
        obtain ⟨T1, T2, T3⟩ := clique_sum hy' (by linarith) hC' hw (by linarith : -y v < 0) hvw.symm
        have r1 := S2 v hv
        have r2 := T2 w hw
        have hδ := lt_gap (k := k) (δ := k - lam) (by linarith)
        have r3 : (lam + 1) * (-(-y v)) ≤ (lam + 1) * ((k - lam) * ∑ v ∈ C', -y v) := by gcongr
        have r4 : (lam + 1) * (-y w) ≤ (lam + 1) * ((k - lam) * ∑ v ∈ C, y v) := by gcongr
        have r5 : 0 < (∑ v ∈ C, y v + ∑ v ∈ C', -y v) *
            (((k : ℝ) - lam) ^ 2 - (k + 2) * (k - lam) + 1) := mul_pos (by linarith) hδ
        nlinarith
      have hne : C.Nonempty := card_pos.1 (by rw [hC.2.1]; omega)
      have hne' : C'.Nonempty := card_pos.1 (by rw [hC'.2.1]; omega)
      obtain ⟨x, hx⟩ := hne
      obtain ⟨x', hx'⟩ := hne'
      obtain ⟨v, hv, w, hw, hvw⟩ := exists_exit G hG hx fun h => disjoint_left.1 hd (hC.1 h) (hC'.1 hx')
      obtain ⟨v', hv', w', hw', hvw'⟩ :=
        exists_exit G hG hx' fun h => disjoint_left.1 hd (hC.1 hx) (hC'.1 h)
      have hwP : w ∉ P := fun h => hw (hC.2.2.2 v hv w h hvw)
      have hwP' : w' ∉ P' := fun h => hw' (hC'.2.2.2 v' hv' w' h hvw')
      have hvP := hC.1 hv
      have hvP' := hC'.1 hv'
      have hwC' : w ∉ C' := fun h => hCC v hv w h hvw
      have hwC : w' ∉ C := fun h => hCC w' h v' hv' hvw'.symm
      obtain ⟨hcard, hE⟩ := clq_star G hC hv
      obtain ⟨hcard', hE'⟩ := clq_star G hC' hv'
      set f := star v (C.erase v) with hf
      set z := star v' (C'.erase v') with hz
      have hf0 : ∀ x ∉ C, f x = 0 := fun x hx =>
        star_out (by rintro rfl; exact hx hv) fun h => hx (mem_erase.1 h).2
      have hz0 : ∀ x ∉ C', z x = 0 := fun x hx =>
        star_out (by rintro rfl; exact hx hv') fun h => hx (mem_erase.1 h).2
      have hfn : ∑ x, f x ^ 2 = k * (k + 1) := by rw [hf, star_norm (notMem_erase v C), hcard]
      have hzn : ∑ x, z x ^ 2 = k * (k + 1) := by rw [hz, star_norm (notMem_erase v' C'), hcard']
      have hvv' : v ≠ v' := by rintro rfl; exact disjoint_left.1 hd hvP hvP'
      have hvC' : v ∉ C' := fun h => disjoint_left.1 hd hvP (hC'.1 h)
      have hvC : v' ∉ C := fun h => disjoint_left.1 hd (hC.1 h) hvP'
      refine courant G borth beig hmu (f := f) (z := z) ?_ (by rw [hfn]; positivity)
        (by rw [hzn]; positivity) ?_
      · refine sum_eq_zero fun x _ => ?_
        by_cases hx : x ∈ C
        · rw [hz0 x fun h => disjoint_left.1 hd (hC.1 hx) (hC'.1 h), mul_zero]
        · rw [hf0 x hx, zero_mul]
      · intro α β
        refine le_trans ?_ (energy_split G hd (fun x hx => hf0 x fun h => hx (hC.1 h))
          (fun x hx => hz0 x fun h => hx (hC'.1 h)) α β {(v, w), (w, v), (v', w'), (w', v')} ?_)
        · have n1 : v ≠ w := by rintro rfl; exact hw hv
          have n2 : v' ≠ w' := by rintro rfl; exact hw' hv'
          have n3 : v ≠ w' := by rintro rfl; exact hwC hv
          have n4 : w ≠ v' := by rintro rfl; exact hwC' hv'
          rw [sum_insert (by simp [n1, n3, hvv']), sum_insert (by simp [n4, n1, hvv', n3]),
            sum_insert (by simp [n2]), sum_singleton]
          have fv : f v = k := by rw [hf, star_center, hcard]
          have zv : z v' = k := by rw [hz, star_center, hcard']
          simp only [adj_one G hvw, adj_one G hvw.symm, adj_one G hvw', adj_one G hvw'.symm, fv, zv,
            hf0 w hw, hz0 w hwC', hf0 w' hwC, hz0 w' hw', hz0 v hvC', hf0 v' hvC, hfn, hzn]
          have h2 := mul_le_mul_of_nonneg_left hE (sq_nonneg α)
          have h3 := mul_le_mul_of_nonneg_left hE' (sq_nonneg β)
          have h4 : gap k * (k * (k + 1)) ≤ (k : ℝ) ^ 2 := by nlinarith
          have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg α)
          have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg β)
          nlinarith
        · have o1 : v ∉ P' := disjoint_left.1 hd hvP
          have o2 : v' ∉ P := disjoint_right.1 hd hvP'
          intro e he
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact ⟨fun h => hwP h.2, fun h => o1 h.1⟩
          · exact ⟨fun h => hwP h.1, fun h => o1 h.2⟩
          · exact ⟨fun h => o2 h.1, fun h => hwP' h.2⟩
          · exact ⟨fun h => o2 h.2, fun h => hwP' h.1⟩

end SecondGap
