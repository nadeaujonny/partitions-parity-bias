import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Cuts control Laplacians on average, and Kemeny's constant is at most `(n - 1) / conductance`

* `trace_nonneg`: let `M` be symmetric with off-diagonal entries `≤ 0` and row sums `≥ 0`, let `G` be
  its inverse, and let `X` be symmetric with `1_S ⬝ X 1_S ≥ 0` for all sets `S`. Then `tr (G X) ≥ 0`.
  The proof is by elimination of one vertex; it does not use the matrix-tree theorem.
* `trace_le`: if every cut of `H` is at most `b` times the cut of `M`, then `tr (M⁻¹ H) ≤ b n`.
* `kemeny_le`, `kemeny_le_conductance`: for a finite Markov chain with stationary distribution `π`
  and hitting times `h`, for every start `u`, `∑ v, π v * h u v ≤ (n - 1) / c`, `c` the conductance.
  The chain need not be reversible.

The proof and the code were written with Claude (Anthropic).
-/

open Finset

noncomputable section

namespace CutTrace

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- The quadratic form of a symmetric matrix as a sum of squares. -/
theorem form_eq (s : Finset V) (M : V → V → ℝ) (hM : ∀ u ∈ s, ∀ v ∈ s, M u v = M v u) (x : V → ℝ) :
    ∑ u ∈ s, x u * ∑ v ∈ s, M u v * x v
      = ∑ u ∈ s, (∑ v ∈ s, M u v) * x u ^ 2
        + (∑ u ∈ s, ∑ v ∈ s, (-M u v) * (x u - x v) ^ 2) / 2 := by
  have h1 : ∑ u ∈ s, ∑ v ∈ s, M u v * x v ^ 2 = ∑ u ∈ s, ∑ v ∈ s, M u v * x u ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => by rw [hM v hv u hu]
  have h2 : ∑ u ∈ s, ∑ v ∈ s, (-M u v) * (x u - x v) ^ 2
      = 2 * ∑ u ∈ s, ∑ v ∈ s, x u * (M u v * x v) - ∑ u ∈ s, ∑ v ∈ s, M u v * x u ^ 2
        - ∑ u ∈ s, ∑ v ∈ s, M u v * x v ^ 2 := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have h3 : ∑ u ∈ s, x u * ∑ v ∈ s, M u v * x v = ∑ u ∈ s, ∑ v ∈ s, x u * (M u v * x v) := by
    simp only [mul_sum]
  have h4 : ∑ u ∈ s, (∑ v ∈ s, M u v) * x u ^ 2 = ∑ u ∈ s, ∑ v ∈ s, M u v * x u ^ 2 := by
    simp only [sum_mul]
  rw [h3, h4, h2, h1]; ring

theorem inv_symm (s : Finset V) (M G : V → V → ℝ) (hM : ∀ u ∈ s, ∀ v ∈ s, M u v = M v u)
    (hG : ∀ u ∈ s, ∀ w ∈ s, ∑ v ∈ s, M u v * G v w = if u = w then 1 else 0) :
    ∀ u ∈ s, ∀ w ∈ s, G u w = G w u := by
  intro u hu w hw
  have e1 : ∑ v ∈ s, G v u * ∑ k ∈ s, M v k * G k w = G w u := by
    rw [sum_congr rfl fun v hv => by rw [hG v hv w hw]]; simp [hw]
  have e2 : ∑ v ∈ s, G v u * ∑ k ∈ s, M v k * G k w = G u w := by
    simp only [mul_sum]; rw [sum_comm]
    have : ∀ k ∈ s, ∑ v ∈ s, G v u * (M v k * G k w) = (if k = u then 1 else 0) * G k w := by
      intro k hk; rw [← hG k hk u hu, sum_mul]
      exact sum_congr rfl fun v hv => by rw [hM v hv k hk]; ring
    rw [sum_congr rfl this]; simp [hu]
  rw [← e2, e1]

theorem inv_diag_nonneg (s : Finset V) (M G : V → V → ℝ) (hM : ∀ u ∈ s, ∀ v ∈ s, M u v = M v u)
    (hoff : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → M u v ≤ 0) (hrow : ∀ u ∈ s, 0 ≤ ∑ v ∈ s, M u v)
    (hG : ∀ u ∈ s, ∀ w ∈ s, ∑ v ∈ s, M u v * G v w = if u = w then 1 else 0) :
    ∀ u ∈ s, 0 ≤ G u u := by
  intro u hu
  have e : ∑ v ∈ s, G v u * ∑ k ∈ s, M v k * G k u = G u u := by
    rw [sum_congr rfl fun v hv => by rw [hG v hv u hu]]; simp [hu]
  rw [← e, form_eq s M hM (fun v => G v u)]
  have a1 : 0 ≤ ∑ v ∈ s, (∑ k ∈ s, M v k) * G v u ^ 2 :=
    sum_nonneg fun v hv => mul_nonneg (hrow v hv) (sq_nonneg _)
  have a2 : 0 ≤ ∑ v ∈ s, ∑ k ∈ s, (-M v k) * (G v u - G k u) ^ 2 :=
    sum_nonneg fun v hv => sum_nonneg fun k hk => by
      by_cases h : v = k
      · subst h; simp
      · exact mul_nonneg (by linarith [hoff v hv k hk h]) (sq_nonneg _)
  linarith

/-- The main inequality, by elimination of a well-chosen vertex `i`. -/
theorem trace_nonneg : ∀ (n : ℕ) (s : Finset V) (M G X : V → V → ℝ), s.card = n →
    (∀ u ∈ s, ∀ v ∈ s, M u v = M v u) → (∀ u ∈ s, ∀ v ∈ s, u ≠ v → M u v ≤ 0) →
    (∀ u ∈ s, 0 ≤ ∑ v ∈ s, M u v) →
    (∀ u ∈ s, ∀ w ∈ s, ∑ v ∈ s, M u v * G v w = if u = w then 1 else 0) →
    (∀ u ∈ s, ∀ v ∈ s, X u v = X v u) → (∀ S ⊆ s, 0 ≤ ∑ u ∈ S, ∑ v ∈ S, X u v) →
    0 ≤ ∑ u ∈ s, ∑ v ∈ s, G u v * X u v := by
  intro n
  induction n with
  | zero => intro s M G X hs; intros; rw [card_eq_zero.mp hs]; simp
  | succ n ih =>
    intro s M G X hs hM hoff hrow hG hX hQ
    have hne : s.Nonempty := card_pos.mp (by omega)
    have Gs := inv_symm s M G hM hG
    have Gd := inv_diag_nonneg s M G hM hoff hrow hG
    -- a good vertex
    obtain ⟨i, hi, hval⟩ : ∃ i ∈ s, 0 ≤ ∑ v ∈ s, M i v * G v v := by
      by_contra hc
      push Not at hc
      have h1 := sum_neg hc hne
      rw [sum_comm] at h1
      have h2 : 0 ≤ ∑ v ∈ s, ∑ u ∈ s, M u v * G v v := sum_nonneg fun v hv => by
        rw [← sum_mul]
        refine mul_nonneg ?_ (Gd v hv)
        rw [sum_congr rfl fun u hu => hM u hu v hv]; exact hrow v hv
      linarith
    set t := s.erase i with ht
    have hts : ∀ v ∈ t, v ∈ s := fun v hv => mem_of_mem_erase hv
    have hti : ∀ v ∈ t, v ≠ i := fun v hv => ne_of_mem_erase hv
    have split : ∀ f : V → ℝ, ∑ v ∈ s, f v = f i + ∑ v ∈ t, f v := fun f => (add_sum_erase s f hi).symm
    set a := M i i with ha
    have hbn : ∀ v ∈ t, M i v ≤ 0 := fun v hv => hoff i hi v (hts v hv) (hti v hv).symm
    have hr := hrow i hi
    rw [split] at hr
    have hapos : 0 < a := by
      have h0 : ∑ v ∈ t, M i v ≤ 0 := sum_nonpos hbn
      rcases lt_or_eq_of_le (show 0 ≤ a by linarith) with h | h
      · exact h
      · exfalso
        have hz : ∑ v ∈ t, M i v = 0 := by linarith
        have hz' := (sum_eq_zero_iff_of_nonpos hbn).mp hz
        have h1 := hG i hi i hi
        rw [split, sum_eq_zero fun v hv => by rw [hz' v hv, zero_mul]] at h1
        rw [← ha, ← h] at h1; simp at h1
    have hane : a ≠ 0 := hapos.ne'
    -- the reduced data
    let M' : V → V → ℝ := fun u v => M u v - M i u * M i v / a
    let X' : V → V → ℝ := fun u v => X u v - (M i u * X i v + X i u * M i v) / a
      - if u = v then X i i * M i u / a else 0
    have key := ih t M' G X' (by rw [ht, card_erase_of_mem hi]; omega)
      (fun u hu v hv => by simp only [M']; rw [hM u (hts u hu) v (hts v hv)]; ring)
      (fun u hu v hv huv => by
        simp only [M']
        have := div_nonneg (mul_nonneg_of_nonpos_of_nonpos (hbn u hu) (hbn v hv)) hapos.le
        linarith [hoff u (hts u hu) v (hts v hv) huv])
      (fun u hu => by
        have h1 := hrow u (hts u hu)
        rw [split, hM u (hts u hu) i hi] at h1
        have h2 : ∑ v ∈ t, M' u v = ∑ v ∈ t, M u v - M i u * (∑ v ∈ t, M i v) / a := by
          simp only [M', sum_sub_distrib, mul_sum, sum_div]
        have h3 : ∑ v ∈ t, M' u v = (M i u + ∑ v ∈ t, M u v) + (-M i u) * (a + ∑ v ∈ t, M i v) / a := by
          rw [h2]; field_simp; ring
        rw [h3]
        have := div_nonneg (mul_nonneg (by linarith [hbn u hu] : 0 ≤ -M i u) hr) hapos.le
        linarith)
      (fun u hu w hw => by
        have h1 := hG u (hts u hu) w (hts w hw)
        have h2 := hG i hi w (hts w hw)
        rw [split] at h1 h2
        rw [if_neg (hti w hw).symm] at h2
        rw [hM u (hts u hu) i hi] at h1
        have h3 : ∑ v ∈ t, M' u v * G v w
            = ∑ v ∈ t, M u v * G v w - M i u / a * ∑ v ∈ t, M i v * G v w := by
          simp only [M', mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun v _ => by ring
        rw [h3, ← h1]
        have h4 : ∑ v ∈ t, M i v * G v w = -(a * G i w) := by linarith
        rw [h4]; field_simp; ring)
      (fun u hu v hv => by
        simp only [X']
        rw [hX u (hts u hu) v (hts v hv)]
        by_cases h : u = v
        · subst h; ring
        · rw [if_neg h, if_neg (Ne.symm h)]; ring)
      (fun S hS => by
        have hSs : S ⊆ s := fun v hv => hts v (hS hv)
        have hiS : i ∉ S := fun h => hti i (hS h) rfl
        have q1 := hQ S hSs
        have q2 := hQ (insert i S) (insert_subset hi hSs)
        rw [sum_insert hiS, sum_insert hiS] at q2
        rw [sum_congr rfl fun u hu => sum_insert (f := fun v => X u v) hiS, sum_add_distrib,
          sum_congr rfl fun u hu => hX u (hSs hu) i hi] at q2
        set p := -(∑ v ∈ S, M i v) / a with hp
        have p0 : 0 ≤ p := div_nonneg (by linarith [sum_nonpos fun v hv => hbn v (hS hv)]) hapos.le
        have p1 : p ≤ 1 := by
          rw [hp, div_le_one hapos]
          have := sum_le_sum_of_subset_of_nonneg (f := fun v => -M i v) hS
            (fun v hv _ => by linarith [hbn v hv])
          simp only [sum_neg_distrib] at this
          linarith
        have e : ∑ u ∈ S, ∑ v ∈ S, X' u v
            = p * (X i i + ∑ v ∈ S, X i v + (∑ v ∈ S, X i v + ∑ u ∈ S, ∑ v ∈ S, X u v))
              + (1 - p) * ∑ u ∈ S, ∑ v ∈ S, X u v := by
          have e1 : ∑ u ∈ S, ∑ v ∈ S, X' u v = ∑ u ∈ S, ∑ v ∈ S, X u v
              - ((∑ u ∈ S, M i u) * (∑ v ∈ S, X i v) + (∑ u ∈ S, X i u) * ∑ v ∈ S, M i v) / a
              - X i i * (∑ u ∈ S, M i u) / a := by
            have d1 : ∑ u ∈ S, ∑ v ∈ S, (if u = v then X i i * M i u / a else 0)
                = X i i * (∑ u ∈ S, M i u) / a := by
              rw [mul_sum, sum_div]
              exact sum_congr rfl fun u hu => by simp [hu]
            rw [← d1, sum_mul_sum, sum_mul_sum]
            simp only [X', ← sum_add_distrib, sum_div, ← sum_sub_distrib]
          rw [e1, hp]; field_simp; ring
        rw [e]
        exact add_nonneg (mul_nonneg p0 q2) (mul_nonneg (by linarith) q1))
    -- the elimination identity
    have g1 : ∀ v ∈ t, ∑ u ∈ t, M i u * G u v = -(a * G i v) := by
      intro v hv
      have h := hG i hi v (hts v hv)
      rw [split, if_neg (hti v hv).symm] at h; linarith
    have x0 : 0 ≤ X i i := by simpa using hQ {i} (by simpa using hi)
    have T' : ∑ u ∈ t, ∑ v ∈ t, G u v * X' u v
        = ∑ u ∈ t, ∑ v ∈ t, G u v * X u v + 2 * ∑ v ∈ t, G i v * X i v
          - X i i / a * ∑ v ∈ t, M i v * G v v := by
      have c1 : ∑ u ∈ t, ∑ v ∈ t, G u v * (M i u * X i v) = -a * ∑ v ∈ t, G i v * X i v := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun v hv => ?_
        rw [show -a * (G i v * X i v) = -(a * G i v) * X i v by ring, ← g1 v hv, sum_mul]
        exact sum_congr rfl fun u _ => by ring
      have c2 : ∑ u ∈ t, ∑ v ∈ t, G u v * (X i u * M i v) = -a * ∑ v ∈ t, G i v * X i v := by
        rw [mul_sum]
        refine sum_congr rfl fun u hu => ?_
        rw [show -a * (G i u * X i u) = -(a * G i u) * X i u by ring, ← g1 u hu, sum_mul]
        exact sum_congr rfl fun v hv => by rw [Gs u (hts u hu) v (hts v hv)]; ring
      have c3 : ∑ u ∈ t, ∑ v ∈ t, G u v * (if u = v then X i i * M i u / a else 0)
          = X i i / a * ∑ v ∈ t, M i v * G v v := by
        rw [mul_sum]
        refine sum_congr rfl fun u hu => ?_
        simp only [mul_ite, mul_zero, sum_ite_eq, hu, if_true]; ring
      have c4 : ∑ u ∈ t, ∑ v ∈ t, G u v * X' u v = ∑ u ∈ t, ∑ v ∈ t, G u v * X u v
          - (∑ u ∈ t, ∑ v ∈ t, G u v * (M i u * X i v)
              + ∑ u ∈ t, ∑ v ∈ t, G u v * (X i u * M i v)) / a
          - ∑ u ∈ t, ∑ v ∈ t, G u v * (if u = v then X i i * M i u / a else 0) := by
        simp only [X', ← sum_add_distrib, sum_div, ← sum_sub_distrib]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      rw [c4, c1, c2, c3]; field_simp; ring
    have T : ∑ u ∈ s, ∑ v ∈ s, G u v * X u v = G i i * X i i + 2 * ∑ v ∈ t, G i v * X i v
        + ∑ u ∈ t, ∑ v ∈ t, G u v * X u v := by
      rw [split, split]
      have : ∑ u ∈ t, ∑ v ∈ s, G u v * X u v
          = ∑ u ∈ t, G i u * X i u + ∑ u ∈ t, ∑ v ∈ t, G u v * X u v := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun u hu => ?_
        rw [split, Gs u (hts u hu) i hi, hX u (hts u hu) i hi]
      rw [this]; ring
    rw [split] at hval
    have fin : ∑ u ∈ s, ∑ v ∈ s, G u v * X u v
        = ∑ u ∈ t, ∑ v ∈ t, G u v * X' u v + X i i / a * (a * G i i + ∑ v ∈ t, M i v * G v v) := by
      rw [T, T']; field_simp; ring
    rw [fin]
    exact add_nonneg key (mul_nonneg (div_nonneg x0 hapos.le) hval)

theorem trace_self (s : Finset V) (M G : V → V → ℝ) (hM : ∀ u ∈ s, ∀ v ∈ s, M u v = M v u)
    (hG : ∀ u ∈ s, ∀ w ∈ s, ∑ v ∈ s, M u v * G v w = if u = w then 1 else 0) :
    ∑ u ∈ s, ∑ v ∈ s, G u v * M u v = s.card := by
  rw [sum_comm]
  have : ∀ v ∈ s, ∑ u ∈ s, G u v * M u v = 1 := by
    intro v hv
    have h := hG v hv v hv
    rw [if_pos rfl] at h; rw [← h]
    exact sum_congr rfl fun u hu => by rw [hM u hu v hv]; ring
  rw [sum_congr rfl this]; simp

/-- Two (grounded) Laplacians: if all cuts of `H` are at most `b` times those of `M`,
the trace of `M⁻¹ H` is at most `b n`, that is, the mean of the generalized eigenvalues is at most `b`. -/
theorem trace_le (s : Finset V) (M G H : V → V → ℝ) (b : ℝ)
    (hM : ∀ u ∈ s, ∀ v ∈ s, M u v = M v u) (hoff : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → M u v ≤ 0)
    (hrow : ∀ u ∈ s, 0 ≤ ∑ v ∈ s, M u v)
    (hG : ∀ u ∈ s, ∀ w ∈ s, ∑ v ∈ s, M u v * G v w = if u = w then 1 else 0)
    (hH : ∀ u ∈ s, ∀ v ∈ s, H u v = H v u)
    (hcut : ∀ S ⊆ s, ∑ u ∈ S, ∑ v ∈ S, H u v ≤ b * ∑ u ∈ S, ∑ v ∈ S, M u v) :
    ∑ u ∈ s, ∑ v ∈ s, G u v * H u v ≤ b * s.card := by
  have h := trace_nonneg s.card s M G (fun u v => b * M u v - H u v) rfl hM hoff hrow hG
    (fun u hu v hv => by rw [hM u hu v hv, hH u hu v hv])
    (fun S hS => by simp only [sum_sub_distrib, ← mul_sum]; linarith [hcut S hS])
  have e : ∑ u ∈ s, ∑ v ∈ s, G u v * (b * M u v - H u v)
      = b * ∑ u ∈ s, ∑ v ∈ s, G u v * M u v - ∑ u ∈ s, ∑ v ∈ s, G u v * H u v := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [e, trace_self s M G hM hG] at h; linarith

/-! ## Markov chains -/

variable [Fintype V]

/-- A finite Markov chain with a positive stationary distribution. -/
structure Chain (V : Type*) [Fintype V] where
  P : V → V → ℝ
  π : V → ℝ
  P_nonneg : ∀ u v, 0 ≤ P u v
  P_sum : ∀ u, ∑ v, P u v = 1
  π_pos : ∀ u, 0 < π u
  π_sum : ∑ u, π u = 1
  stationary : ∀ v, ∑ u, π u * P u v = π v

/-- `h u v` is the expected time to reach `v` from `u` (first-step equations). -/
def IsHitting (C : Chain V) (h : V → V → ℝ) : Prop :=
  (∀ v, h v v = 0) ∧ ∀ u v, u ≠ v → h u v = 1 + ∑ w, C.P u w * h w v

/-- The probability flow out of `S`. -/
def flow (C : Chain V) (S : Finset V) : ℝ := ∑ u ∈ S, ∑ v ∈ Sᶜ, C.π u * C.P u v

/-- `diag π (1 - P)` -/
def A (C : Chain V) (u v : V) : ℝ := (if u = v then C.π u else 0) - C.π u * C.P u v
/-- its symmetric part -/
def B (C : Chain V) (u v : V) : ℝ := (A C u v + A C v u) / 2

theorem A_row (C : Chain V) (u : V) : ∑ v, A C u v = 0 := by
  simp [A, sum_sub_distrib, ← mul_sum, C.P_sum]
theorem A_col (C : Chain V) (v : V) : ∑ u, A C u v = 0 := by
  simp [A, sum_sub_distrib, C.stationary]
theorem B_symm (C : Chain V) (u v : V) : B C u v = B C v u := by simp only [B]; ring
theorem B_row (C : Chain V) (u : V) : ∑ v, B C u v = 0 := by
  simp only [B, ← sum_div, sum_add_distrib, A_row, A_col]; simp
theorem B_col (C : Chain V) (v : V) : ∑ u, B C u v = 0 := by
  rw [sum_congr rfl fun u _ => B_symm C u v]; exact B_row C v
theorem B_off (C : Chain V) (u v : V) (h : u ≠ v) : B C u v ≤ 0 := by
  simp only [B, A, if_neg h, if_neg h.symm]
  have := mul_nonneg (C.π_pos u).le (C.P_nonneg u v)
  have := mul_nonneg (C.π_pos v).le (C.P_nonneg v u)
  linarith

/-- the Dirichlet form -/
def E (C : Chain V) (x : V → ℝ) : ℝ := ∑ u, x u * ∑ v, B C u v * x v

theorem E_eq (C : Chain V) (x : V → ℝ) : E C x = (∑ u, ∑ v, (-B C u v) * (x u - x v) ^ 2) / 2 := by
  have h := form_eq univ (B C) (fun u _ v _ => B_symm C u v) x
  simp only [B_row, zero_mul, sum_const_zero, zero_add] at h
  exact h

theorem E_term (C : Chain V) (x : V → ℝ) (u v : V) : 0 ≤ (-B C u v) * (x u - x v) ^ 2 := by
  by_cases h : u = v
  · subst h; simp
  · exact mul_nonneg (by linarith [B_off C u v h]) (sq_nonneg _)

theorem E_nonneg (C : Chain V) (x : V → ℝ) : 0 ≤ E C x := by
  rw [E_eq]; exact div_nonneg (sum_nonneg fun u _ => sum_nonneg fun v _ => E_term C x u v) (by norm_num)

theorem E_eq_A (C : Chain V) (x : V → ℝ) : E C x = ∑ u, x u * ∑ v, A C u v * x v := by
  have h : ∑ u, ∑ v, x u * (A C v u * x v) = ∑ u, ∑ v, x u * (A C u v * x v) := by
    rw [sum_comm]; exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have e : E C x = (∑ u, ∑ v, x u * (A C u v * x v) + ∑ u, ∑ v, x u * (A C v u * x v)) / 2 := by
    simp only [E, B, mul_sum, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [e, h]; simp only [mul_sum]; ring

/-- the flow as a quadratic form -/
theorem flow_eq (C : Chain V) (S : Finset V) : ∑ u ∈ S, ∑ v ∈ S, B C u v = flow C S := by
  have h1 : ∑ u ∈ S, ∑ v ∈ S, A C v u = ∑ u ∈ S, ∑ v ∈ S, A C u v := sum_comm
  have h2 : ∑ u ∈ S, ∑ v ∈ S, B C u v = ∑ u ∈ S, ∑ v ∈ S, A C u v := by
    simp only [B, ← sum_div, sum_add_distrib]; rw [h1]; ring
  rw [h2, flow]
  refine sum_congr rfl fun u hu => ?_
  have h3 := A_row C u
  rw [← sum_add_sum_compl S] at h3
  have h4 : ∑ v ∈ Sᶜ, A C u v = -∑ v ∈ Sᶜ, C.π u * C.P u v := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v hv => ?_
    have : u ≠ v := fun h => (mem_compl.mp hv) (h ▸ hu)
    simp [A, this]
  linarith

/-- positive flow out of every nontrivial set, quantified by `σ` -/
def Expands (C : Chain V) (σ : ℝ) : Prop :=
  ∀ S : Finset V, σ * ((∑ u ∈ S, C.π u) * ∑ u ∈ Sᶜ, C.π u) ≤ flow C S

theorem const_of_E (C : Chain V) {σ : ℝ} (hσ : 0 < σ) (hC : Expands C σ) (x : V → ℝ)
    (hx : E C x = 0) : ∀ p q, x p = x q := by
  intro p q
  by_contra hne
  rw [E_eq] at hx
  have h0 : ∑ u, ∑ v, (-B C u v) * (x u - x v) ^ 2 = 0 := by linarith
  have h1 := (sum_eq_zero_iff_of_nonneg fun u _ => sum_nonneg fun v _ => E_term C x u v).mp h0
  have h2 : ∀ u v, (-B C u v) * (x u - x v) ^ 2 = 0 := fun u v =>
    (sum_eq_zero_iff_of_nonneg fun v _ => E_term C x u v).mp (h1 u (mem_univ _)) v (mem_univ _)
  let S : Finset V := univ.filter fun w => x w = x p
  have hf : flow C S = 0 := by
    refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    have hu' : x u = x p := by simpa [S] using hu
    have hv' : x v ≠ x p := by simpa [S] using hv
    have huv : u ≠ v := fun h => hv' (h ▸ hu')
    have hs : (x u - x v) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr fun h => hv' (h ▸ hu'))
    have hB : B C u v = 0 := by
      rcases mul_eq_zero.mp (h2 u v) with h | h
      · linarith
      · exact absurd h hs
    simp only [B, A, if_neg huv, if_neg huv.symm] at hB
    have := mul_nonneg (C.π_pos u).le (C.P_nonneg u v)
    have := mul_nonneg (C.π_pos v).le (C.P_nonneg v u)
    linarith
  have hS := hC S
  have a1 : 0 < ∑ u ∈ S, C.π u := sum_pos (fun u _ => C.π_pos u) ⟨p, by simp [S]⟩
  have a2 : 0 < ∑ u ∈ Sᶜ, C.π u :=
    sum_pos (fun u _ => C.π_pos u) ⟨q, by simp only [S, mem_compl, mem_filter, mem_univ, true_and]; exact fun h => hne h.symm⟩
  have := mul_pos hσ (mul_pos a1 a2)
  linarith

/-- The grounded inverse exists. -/
theorem exists_green (C : Chain V) {σ : ℝ} (hσ : 0 < σ) (hC : Expands C σ) (z : V) :
    ∃ G : V → V → ℝ, (∀ u w, u ≠ z → w ≠ z → ∑ v ∈ univ.erase z, B C u v * G v w = if u = w then 1 else 0)
      ∧ (∀ u, G u z = 0) ∧ ∀ u, G z u = 0 := by
  let N : Matrix V V ℝ := fun u v => if u = z ∨ v = z then (if u = v then 1 else 0) else B C u v
  have hdet : N.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hz : x z = 0 := by
      have := congrFun hx z
      simpa [Matrix.mulVec, dotProduct, N] using this
    have hu : ∀ u, x u * ∑ v, B C u v * x v = 0 := by
      intro u
      by_cases h : u = z
      · rw [h, hz, zero_mul]
      · have h1 := congrFun hx u
        have h2 : ∑ v, B C u v * x v = ∑ v, N u v * x v := by
          refine sum_congr rfl fun v _ => ?_
          by_cases hv : v = z
          · rw [hv, hz]; simp
          · simp [N, h, hv]
        rw [h2]
        have h3 : ∑ v, N u v * x v = 0 := by simpa [Matrix.mulVec, dotProduct] using h1
        rw [h3, mul_zero]
    have hE : E C x = 0 := sum_eq_zero fun u _ => hu u
    exact hx0 (funext fun u => by rw [const_of_E C hσ hC x hE u z, hz]; rfl)
  have hinv : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨fun u w => if u = z ∨ w = z then 0 else N⁻¹ u w, ?_, fun u => by simp, fun u => by simp⟩
  intro u w hu hw
  have h := congrFun (congrFun hinv u) w
  rw [Matrix.mul_apply, Matrix.one_apply, ← add_sum_erase univ _ (mem_univ z)] at h
  rw [← h]
  have : N u z = 0 := by simp [N, hu]
  rw [this, zero_mul, zero_add]
  refine sum_congr rfl fun v hv => ?_
  have hv' := ne_of_mem_erase hv
  simp [N, hu, hv', hw]

/-- first-step equations in matrix form -/
theorem A_hitting (C : Chain V) (h : V → V → ℝ) (hh : IsHitting C h) (w v : V) :
    ∑ x, A C w x * h x v = C.π w - if w = v then 1 else 0 := by
  have off : ∀ w, w ≠ v → ∑ x, A C w x * h x v = C.π w := by
    intro w hw
    have e : ∑ x, A C w x * h x v = C.π w * (h w v - ∑ x, C.P w x * h x v) := by
      simp only [A, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true,
        mul_sub, mul_sum, mul_assoc]
    rw [e, hh.2 w v hw]; ring
  by_cases hw : w = v
  · subst hw
    have tot : ∑ u, ∑ x, A C u x * h x w = 0 := by
      rw [sum_comm]; simp only [← sum_mul, A_col, zero_mul, sum_const_zero]
    rw [← add_sum_erase univ _ (mem_univ w), sum_congr rfl fun u hu => off u (ne_of_mem_erase hu)] at tot
    have hp := C.π_sum
    rw [← add_sum_erase univ _ (mem_univ w)] at hp
    rw [if_pos rfl]; linarith
  · rw [off w hw, if_neg hw, sub_zero]

/-- The mean hitting time of a random target does not depend on the start. -/
theorem random_target (C : Chain V) {σ : ℝ} (hσ : 0 < σ) (hC : Expands C σ) (h : V → V → ℝ)
    (hh : IsHitting C h) (p q : V) : ∑ v, C.π v * h p v = ∑ v, C.π v * h q v := by
  refine const_of_E C hσ hC (fun u => ∑ v, C.π v * h u v) ?_ p q
  rw [E_eq_A]
  refine sum_eq_zero fun u _ => ?_
  have : ∑ x, A C u x * ∑ v, C.π v * h x v = ∑ v, C.π v * ∑ x, A C u x * h x v := by
    simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => by ring
  rw [this]
  simp only [A_hitting C h hh, mul_sub, sum_sub_distrib, ← sum_mul, C.π_sum]
  simp

/-- **Kemeny's constant**: with `flow S ≥ σ π(S) π(Sᶜ)` for all `S`, it is at most `(n - 1) / σ`. -/
theorem kemeny_le (C : Chain V) {σ : ℝ} (hσ : 0 < σ) (hC : Expands C σ) (h : V → V → ℝ)
    (hh : IsHitting C h) (z : V) : ∑ v, C.π v * h z v ≤ (Fintype.card V - 1) / σ := by
  obtain ⟨G, hG, Gz, zG⟩ := exists_green C hσ hC z
  have hG' : ∀ u ∈ univ.erase z, ∀ w ∈ univ.erase z,
      ∑ v ∈ univ.erase z, B C u v * G v w = if u = w then 1 else 0 :=
    fun u hu w hw => hG u w (ne_of_mem_erase hu) (ne_of_mem_erase hw)
  have Gs : ∀ u w, G u w = G w u := by
    intro u w
    by_cases h1 : u = z
    · rw [h1, zG, Gz]
    by_cases h2 : w = z
    · rw [h2, zG, Gz]
    exact inv_symm (univ.erase z) (B C) G (fun u _ v _ => B_symm C u v) hG' u (by simp [h1]) w (by simp [h2])
  -- the potential of a unit current from `u` to `v`
  have pot : ∀ u v w, ∑ x, B C w x * (G x u - G x v) = (if w = u then 1 else 0) - if w = v then 1 else 0 := by
    have col : ∀ u w, w ≠ z → ∑ x, B C w x * G x u = if w = u ∧ u ≠ z then 1 else 0 := by
      intro u w hw
      rw [← add_sum_erase univ _ (mem_univ z), zG, mul_zero, zero_add]
      by_cases hu : u = z
      · simp [hu, Gz]
      · rw [hG w u hw hu]; simp [hu]
    have off : ∀ u v w, w ≠ z → ∑ x, B C w x * (G x u - G x v) = (if w = u then 1 else 0) - if w = v then 1 else 0 := by
      intro u v w hw
      simp only [mul_sub, sum_sub_distrib]
      rw [col u w hw, col v w hw]
      congr 1
      · by_cases h1 : w = u
        · simp [h1, h1 ▸ hw]
        · simp [h1]
      · by_cases h1 : w = v
        · simp [h1, h1 ▸ hw]
        · simp [h1]
    intro u v w
    by_cases hw : w = z
    · subst hw
      have tot : ∑ y, ∑ x, B C y x * (G x u - G x v) = 0 := by
        rw [sum_comm]; simp only [← sum_mul, B_col, zero_mul, sum_const_zero]
      have tot2 : ∑ y, (((if y = u then 1 else 0) - if y = v then 1 else 0 : ℝ)) = 0 := by
        rw [sum_sub_distrib]; simp
      rw [← add_sum_erase univ _ (mem_univ w)] at tot tot2
      rw [sum_congr rfl fun y hy => off u v y (ne_of_mem_erase hy)] at tot
      linarith
    · exact off u v w hw
  -- commute times are at most the resistances of the symmetrized chain
  have comm : ∀ u v, h u v + h v u ≤ G u u + G v v - 2 * G u v := by
    intro u v
    let f : V → ℝ := fun w => h w v - h w u
    let g : V → ℝ := fun w => G w u - G w v
    have ind : ∀ (y : V → ℝ), ∑ w, y w * ((if w = u then 1 else 0) - if w = v then 1 else 0) = y u - y v := by
      intro y; simp [mul_sub, sum_sub_distrib]
    have hAf : ∀ w, ∑ x, A C w x * f x = (if w = u then 1 else 0) - if w = v then 1 else 0 := by
      intro w
      simp only [f, mul_sub, sum_sub_distrib, A_hitting C h hh]; ring
    have hBg : ∀ w, ∑ x, B C w x * g x = (if w = u then 1 else 0) - if w = v then 1 else 0 := pot u v
    have Ef : E C f = f u - f v := by
      rw [E_eq_A, sum_congr rfl fun w _ => by rw [hAf w]]; exact ind f
    have Eg : ∑ w, g w * ∑ x, B C w x * g x = g u - g v := by
      rw [sum_congr rfl fun w _ => by rw [hBg w]]; exact ind g
    have Efg : ∑ w, f w * ∑ x, B C w x * g x = f u - f v := by
      rw [sum_congr rfl fun w _ => by rw [hBg w]]; exact ind f
    have Egf : ∑ w, g w * ∑ x, B C w x * f x = f u - f v := by
      rw [← Efg]; simp only [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun w _ => sum_congr rfl fun x _ => by rw [B_symm C x w]; ring
    have hd := E_nonneg C (fun w => f w - g w)
    have ex : E C (fun w => f w - g w) = E C f - ∑ w, f w * ∑ x, B C w x * g x
        - ∑ w, g w * ∑ x, B C w x * f x + ∑ w, g w * ∑ x, B C w x * g x := by
      simp only [E, mul_sub, sub_mul, sum_sub_distrib]; ring
    rw [ex, Ef, Efg, Egf, Eg] at hd
    simp only [f, g, hh.1 u, hh.1 v] at hd
    rw [Gs v u] at hd; linarith
  -- averaging
  set K := ∑ v, C.π v * h z v with hK
  have K1 : ∑ u, ∑ v, C.π u * C.π v * h u v = K := by
    have : ∀ u, ∑ v, C.π u * C.π v * h u v = C.π u * K := by
      intro u
      rw [hK, ← random_target C hσ hC h hh u z, mul_sum]
      exact sum_congr rfl fun v _ => by ring
    rw [sum_congr rfl fun u _ => this u, ← sum_mul, C.π_sum, one_mul]
  have K2 : ∑ u, ∑ v, C.π u * C.π v * h v u = K := by
    rw [← K1, sum_comm]; exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  let W : V → V → ℝ := fun u v => (if u = v then C.π u else 0) - C.π u * C.π v
  have K3 : 2 * K ≤ 2 * ∑ u, ∑ v, G u v * W u v := by
    have l : 2 * K = ∑ u, ∑ v, C.π u * C.π v * (h u v + h v u) := by
      simp only [mul_add, sum_add_distrib]; rw [K1, K2]; ring
    have m1 : ∑ u, ∑ v, C.π u * C.π v * G u u = ∑ u, C.π u * G u u := by
      refine sum_congr rfl fun u _ => ?_
      rw [show ∑ v, C.π u * C.π v * G u u = (∑ v, C.π v) * (C.π u * G u u) by
        rw [sum_mul]; exact sum_congr rfl fun v _ => by ring, C.π_sum, one_mul]
    have m2 : ∑ u, ∑ v, C.π u * C.π v * G v v = ∑ u, C.π u * G u u := by
      rw [← m1, sum_comm]; exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    have m3 : ∑ u, ∑ v, G u v * W u v = ∑ u, C.π u * G u u - ∑ u, ∑ v, C.π u * C.π v * G u v := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      simp only [W, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
      congr 1
      · ring
      · exact sum_congr rfl fun v _ => by ring
    have r : ∑ u, ∑ v, C.π u * C.π v * (G u u + G v v - 2 * G u v) = 2 * ∑ u, ∑ v, G u v * W u v := by
      have : ∑ u, ∑ v, C.π u * C.π v * (G u u + G v v - 2 * G u v)
          = ∑ u, ∑ v, C.π u * C.π v * G u u + ∑ u, ∑ v, C.π u * C.π v * G v v
            - 2 * ∑ u, ∑ v, C.π u * C.π v * G u v := by
        simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      rw [this, m1, m2, m3]; ring
    rw [l, ← r]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (comm u v) (mul_nonneg (C.π_pos u).le (C.π_pos v).le)
  have K4 : ∑ u, ∑ v, G u v * W u v = ∑ u ∈ univ.erase z, ∑ v ∈ univ.erase z, G u v * W u v := by
    rw [← add_sum_erase univ _ (mem_univ z), sum_eq_zero fun v _ => by rw [zG, zero_mul], zero_add]
    refine sum_congr rfl fun u _ => ?_
    rw [← add_sum_erase univ _ (mem_univ z), Gz, zero_mul, zero_add]
  have K5 := trace_le (univ.erase z) (B C) G (fun u v => σ * W u v) 1 (fun u _ v _ => B_symm C u v)
    (fun u _ v _ huv => B_off C u v huv)
    (fun u hu => by
      have := B_row C u
      rw [← add_sum_erase univ _ (mem_univ z)] at this
      linarith [B_off C u z (ne_of_mem_erase hu)])
    hG' (fun u _ v _ => by
      simp only [W]
      by_cases huv : u = v
      · subst huv; rfl
      · rw [if_neg huv, if_neg (Ne.symm huv)]; ring)
    (fun S _ => by
      rw [one_mul, flow_eq]
      refine le_trans (le_of_eq ?_) (hC S)
      have hc : ∑ u ∈ Sᶜ, C.π u = 1 - ∑ u ∈ S, C.π u := by
        rw [← C.π_sum, ← sum_add_sum_compl S]; ring
      rw [hc]
      simp only [W, ← mul_sum, sum_sub_distrib]
      congr 1
      rw [← sum_mul, mul_sub, mul_one]
      congr 1
      exact sum_congr rfl fun u hu => by simp [hu])
  have K6 : ∑ u ∈ univ.erase z, ∑ v ∈ univ.erase z, G u v * (σ * W u v)
      = σ * ∑ u, ∑ v, G u v * W u v := by
    rw [K4]; simp only [mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have hn : ((univ.erase z).card : ℝ) = Fintype.card V - 1 := by
    rw [card_erase_of_mem (mem_univ z), card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨z⟩)]; simp
  rw [K6, one_mul, hn] at K5
  rw [le_div_iff₀ hσ]
  nlinarith

/-- **Kemeny's constant is at most `(n - 1) / c`** if the chain has conductance at least `c`:
`flow S ≥ c * min (π S) (π Sᶜ)` for all `S`. -/
theorem kemeny_le_conductance (C : Chain V) {c : ℝ} (hc : 0 < c)
    (hcond : ∀ S : Finset V, c * min (∑ u ∈ S, C.π u) (∑ u ∈ Sᶜ, C.π u) ≤ flow C S)
    (h : V → V → ℝ) (hh : IsHitting C h) (z : V) :
    ∑ v, C.π v * h z v ≤ (Fintype.card V - 1) / c := by
  refine kemeny_le C hc (fun S => le_trans ?_ (hcond S)) h hh z
  have a : 0 ≤ ∑ u ∈ S, C.π u := sum_nonneg fun u _ => (C.π_pos u).le
  have b : 0 ≤ ∑ u ∈ Sᶜ, C.π u := sum_nonneg fun u _ => (C.π_pos u).le
  have e : ∑ u ∈ S, C.π u + ∑ u ∈ Sᶜ, C.π u = 1 := by rw [sum_add_sum_compl, C.π_sum]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hc.le
  · nlinarith
  · nlinarith

end CutTrace

#print axioms CutTrace.trace_le
#print axioms CutTrace.kemeny_le_conductance
