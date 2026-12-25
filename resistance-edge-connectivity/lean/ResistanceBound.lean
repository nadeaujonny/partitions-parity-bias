import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Sqrt

/-!
# A sharp bound for effective resistance in terms of edge-connectivity

In a simple `λ`-edge-connected graph with `h` vertices, every edge a unit resistor, every effective
resistance is at most `(h - 1) / c_λ`, where `c_λ` is the sum of the first `λ` terms of
`1, 2, 2, 3, 3, 3, …`. Main results: `interval_inequality`, `effectiveResistance_le`.

The proof and the code were written with Claude (Anthropic).
-/


open Finset

namespace ResistanceBound

/-- Projection of `ζ` onto the closed convex cone of monotone sequences. -/
lemma exists_monotone_proj {n : ℕ} (ζ : Fin n → ℝ) :
    ∃ z : Fin n → ℝ, Monotone z ∧
      ∀ w : Fin n → ℝ, Monotone w → ∑ i, (ζ i - z i) * (w i - z i) ≤ 0 := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := {w | ∀ i j, i ≤ j → w i ≤ w j}
  have hne : K.Nonempty := ⟨0, fun i j _ => by simp⟩
  have hcl : IsClosed K := by
    have : K = ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {w : EuclideanSpace ℝ (Fin n) | w i ≤ w j} := by
      ext w; simp [K]
    rw [this]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le (by fun_prop) (by fun_prop)
  have hconv : Convex ℝ K := by
    intro u hu v hv a b ha hb _ i j hij
    have h1 := mul_le_mul_of_nonneg_left (hu i j hij) ha
    have h2 := mul_le_mul_of_nonneg_left (hv i j hij) hb
    simpa using add_le_add h1 h2
  obtain ⟨z, hz, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv
    (WithLp.toLp 2 ζ)
  rw [norm_eq_iInf_iff_real_inner_le_zero hconv hz] at hmin
  refine ⟨fun i => z i, fun i j h => hz i j h, fun w hw => ?_⟩
  have h := hmin (WithLp.toLp 2 w) (fun i j hij => hw hij)
  rw [PiLp.inner_apply] at h
  simpa [mul_comm] using h

/-- The only consequence of the projection that is needed: the error `ζ - z` pairs
non-positively with every `W` which is monotone inside the level sets of `z`. -/
lemma block_pairing {n : ℕ} {ζ z : Fin n → ℝ} (hz : Monotone z)
    (hproj : ∀ w : Fin n → ℝ, Monotone w → ∑ i, (ζ i - z i) * (w i - z i) ≤ 0)
    (W : Fin n → ℝ) (hW : ∀ i j, i ≤ j → z i = z j → W i ≤ W j) :
    ∑ i, (ζ i - z i) * W i ≤ 0 := by
  have key : ∃ ε : ℝ, 0 < ε ∧ ∀ i j, z i < z j → ε * (W i - W j) ≤ z j - z i := by
    have h1 : ∀ p : Fin n × Fin n, ∃ ε : ℝ, 0 < ε ∧
        ∀ δ, 0 < δ → δ ≤ ε → z p.1 < z p.2 → δ * (W p.1 - W p.2) ≤ z p.2 - z p.1 := by
      intro p
      by_cases hp : z p.1 < z p.2
      · refine ⟨(z p.2 - z p.1) / (|W p.1 - W p.2| + 1), by
          have : 0 < z p.2 - z p.1 := by linarith
          positivity, fun δ hδ hle _ => ?_⟩
        have hpos : 0 < |W p.1 - W p.2| + 1 := by positivity
        have h2 : δ * (|W p.1 - W p.2| + 1) ≤ z p.2 - z p.1 := (le_div_iff₀ hpos).1 hle
        have h3 := mul_le_mul_of_nonneg_left (le_abs_self (W p.1 - W p.2)) hδ.le
        nlinarith
      · exact ⟨1, one_pos, fun _ _ _ h => absurd h hp⟩
    choose ε hε hε' using h1
    by_cases hn : Nonempty (Fin n × Fin n)
    · refine ⟨univ.inf' univ_nonempty ε, (Finset.lt_inf'_iff _).2 fun p _ => hε p, fun i j hij => ?_⟩
      exact hε' (i, j) _ ((Finset.lt_inf'_iff _).2 fun p _ => hε p)
        (Finset.inf'_le _ (mem_univ (i, j))) hij
    · exact ⟨1, one_pos, fun i j _ => absurd ⟨(i, j)⟩ hn⟩
  obtain ⟨ε, hε, hεW⟩ := key
  have hmono : Monotone (fun i => z i + ε * W i) := by
    intro i j hij
    rcases (hz hij).eq_or_lt with h | h
    · have := mul_le_mul_of_nonneg_left (hW i j hij h) hε.le
      simp only; linarith
    · have := hεW i j h
      simp only; nlinarith
  have h := hproj _ hmono
  have h2 : ε * ∑ i, (ζ i - z i) * W i ≤ 0 := by
    rw [mul_sum]
    refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) h
    ring
  exact nonpos_of_mul_nonpos_right h2 hε

/-- Telescoping along `Fin (M+1)`. -/
lemma telescope {M : ℕ} (z : Fin (M + 1) → ℝ) (a b : Fin (M + 1)) (hab : a ≤ b) :
    z b - z a = ∑ k : Fin M,
      if a.val ≤ k.val ∧ k.val < b.val then z k.succ - z k.castSucc else 0 := by
  let Z : ℕ → ℝ := fun i => if h : i < M + 1 then z ⟨i, h⟩ else 0
  have hZ : ∀ k : Fin M, z k.succ - z k.castSucc = Z (k.val + 1) - Z k.val := by
    intro k
    have h1 : k.val + 1 < M + 1 := by omega
    have h2 : k.val < M + 1 := by omega
    simp only [Z, h1, h2, dif_pos]
    rfl
  simp_rw [hZ]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => if a.val ≤ k ∧ k < b.val then Z (k + 1) - Z k else 0) M, ← sum_filter]
  have : (range M).filter (fun k => a.val ≤ k ∧ k < b.val) = Ico a.val b.val := by
    ext k; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Finset.sum_Ico_sub Z (by exact_mod_cast hab)]
  have ha : a.val ≤ M := by omega
  have hb : b.val ≤ M := by omega
  simp [Z, ha, hb]

/-- Pairs `(a,b)` with `a ≤ k < b`, weighted by `(2q - 2(b-a))₊`. -/
lemma level_weight (M q : ℕ) (k : ℕ) :
    ∑ p : Fin (M + 1) × Fin (M + 1),
      (if p.1.val ≤ k ∧ k < p.2.val then
        max (2 * (q : ℝ) - 2 * ((p.2.val : ℝ) - p.1.val)) 0 else 0)
      ≤ ∑ l ∈ range q, (l : ℝ) * (2 * q - 2 * l) := by
  classical
  rw [← sum_filter]
  set S := univ.filter (fun p : Fin (M + 1) × Fin (M + 1) => p.1.val ≤ k ∧ k < p.2.val) with hS
  have h1 : ∑ p ∈ S, max (2 * (q : ℝ) - 2 * ((p.2.val : ℝ) - p.1.val)) 0
      = ∑ p ∈ S.filter (fun p => p.2.val - p.1.val < q),
          (2 * (q : ℝ) - 2 * ((p.2.val - p.1.val : ℕ) : ℝ)) := by
    symm
    rw [sum_filter]
    refine sum_congr rfl fun p hp => ?_
    have hp' : p.1.val ≤ k ∧ k < p.2.val := by simpa [hS] using hp
    have hle : p.1.val ≤ p.2.val := by omega
    rw [Nat.cast_sub hle]
    split_ifs with h
    · refine (max_eq_left ?_).symm
      have : ((p.2.val - p.1.val : ℕ) : ℝ) < q := by exact_mod_cast h
      rw [Nat.cast_sub hle] at this
      linarith
    · refine (max_eq_right ?_).symm
      have : (q : ℝ) ≤ ((p.2.val - p.1.val : ℕ) : ℝ) := by exact_mod_cast not_lt.1 h
      rw [Nat.cast_sub hle] at this
      linarith
  rw [h1, ← sum_fiberwise_of_maps_to (g := fun p => p.2.val - p.1.val) (t := range q)
    (fun p hp => by simpa using (mem_filter.1 hp).2)]
  refine sum_le_sum fun l hl => ?_
  have hlq : (l : ℝ) < q := by exact_mod_cast mem_range.1 hl
  set T := (S.filter (fun p => p.2.val - p.1.val < q)).filter
    (fun p => p.2.val - p.1.val = l) with hT
  have hcard : T.card ≤ l := by
    have hinj : T.card ≤ (Ioc (k - l : ℤ) k).card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1.val : ℤ)) ?_ ?_
      · intro p hp
        have hp' : ((p.1.val ≤ k ∧ k < p.2.val) ∧ p.2.val - p.1.val < q) ∧
            p.2.val - p.1.val = l := by simpa [hT, hS] using hp
        simp only [coe_Ioc, Set.mem_Ioc]
        omega
      · intro p hp p' hp' h
        have h1 : ((p.1.val ≤ k ∧ k < p.2.val) ∧ p.2.val - p.1.val < q) ∧
            p.2.val - p.1.val = l := by simpa [hT, hS] using hp
        have h2 : ((p'.1.val ≤ k ∧ k < p'.2.val) ∧ p'.2.val - p'.1.val < q) ∧
            p'.2.val - p'.1.val = l := by simpa [hT, hS] using hp'
        have h3 : p.1.val = p'.1.val := by simpa using h
        ext <;> omega
    simpa using hinj
  calc ∑ p ∈ T, (2 * (q : ℝ) - 2 * ((p.2.val - p.1.val : ℕ) : ℝ))
      = ∑ _p ∈ T, (2 * (q : ℝ) - 2 * l) := by
        refine sum_congr rfl fun p hp => ?_
        rw [(mem_filter.1 hp).2]
    _ = T.card * (2 * (q : ℝ) - 2 * l) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ l * (2 * (q : ℝ) - 2 * l) := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by linarith)

lemma sum_weight (q : ℕ) :
    ∑ l ∈ range q, (l : ℝ) * (2 * q - 2 * l) = q * ((q : ℝ) ^ 2 - 1) / 3 := by
  have h : ∀ (n : ℕ) (t : ℝ), ∑ l ∈ range n, (l : ℝ) * (2 * t - 2 * l)
      = t * (n * (n - 1)) - (n - 1) * n * (2 * n - 1) / 3 := by
    intro n t
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [h]; ring

lemma swap_sum {n : ℕ} (e : Fin n → ℝ) (P : Fin n → Fin n → ℝ) :
    ∑ i, e i * (4 * (∑ b, P i b - ∑ a, P a i))
      = ∑ p : Fin n × Fin n, P p.1 p.2 * (4 * e p.1 - 4 * e p.2) := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ i, e i * (4 * (∑ b, P i b - ∑ a, P a i))
      = ∑ b, P i b * (4 * e i) - ∑ a, P a i * (4 * e i) := by
    intro i; rw [← sum_mul, ← sum_mul]; ring
  simp_rw [h1, mul_sub, sum_sub_distrib]
  congr 1
  exact sum_comm

/-- The dual certificate: inequality (2) of the note. -/
lemma all_pairs {M : ℕ} (q : ℕ) (x : Fin (M + 1) → ℝ) (hx : Monotone x) :
    ∃ z : Fin (M + 1) → ℝ, Monotone z ∧
      x (Fin.last M) - x 0 - M / 2 ≤ z (Fin.last M) - z 0 ∧
      ∑ p ∈ univ.filter (fun p : Fin (M + 1) × Fin (M + 1) => p.1 < p.2),
        max (2 * q * (z p.2 - z p.1) - (x p.2 - x p.1) ^ 2) 0
        ≤ q * ((q : ℝ) ^ 2 - 1) / 3 * (z (Fin.last M) - z 0) := by
  classical
  set ζ : Fin (M + 1) → ℝ := fun a => x a - (a.val : ℝ) / 2 with hζ
  obtain ⟨z, hz, hproj⟩ := exists_monotone_proj ζ
  refine ⟨z, hz, ?_, ?_⟩
  · -- the ends
    have h1 : ζ (Fin.last M) ≤ z (Fin.last M) := by
      have h := block_pairing hz hproj (fun i => if i = Fin.last M then 1 else 0) (by
        intro i j hij _
        by_cases hi : i = Fin.last M
        · have : j = Fin.last M := le_antisymm (Fin.le_last j) (hi ▸ hij)
          simp [hi, this]
        · simp only [hi, if_false]; split_ifs <;> norm_num)
      simp at h; linarith
    have h0 : z 0 ≤ ζ 0 := by
      have h := block_pairing hz hproj (fun i => if i = 0 then -1 else 0) (by
        intro i j hij _
        by_cases hj : j = 0
        · have : i = 0 := le_antisymm (hj ▸ hij) (Fin.zero_le i)
          simp [hj, this]
        · simp only [hj, if_false]; split_ifs <;> norm_num)
      simp at h; linarith
    simp only [hζ, Fin.val_last, Fin.val_zero, Nat.cast_zero] at h1 h0
    linarith
  · -- the main estimate
    let φ : Fin (M + 1) → Fin (M + 1) → ℝ := fun a b =>
      if 4 * (x b - x a) < 2 * q + 4 * (z b - z a) then 1 else 0
    let P : Fin (M + 1) → Fin (M + 1) → ℝ := fun a b => max (z b - z a) 0 * φ a b
    have hφ : ∀ a b, 0 ≤ φ a b := fun a b => by simp only [φ]; split_ifs <;> norm_num
    let W : Fin (M + 1) → ℝ := fun c => 4 * (∑ b, P c b - ∑ a, P a c)
    have hW : ∀ i j, i ≤ j → z i = z j → W i ≤ W j := by
      intro i j hij hzz
      have hxx := hx hij
      have h1 : ∑ b, P i b ≤ ∑ b, P j b := by
        refine sum_le_sum fun b _ => ?_
        simp only [P, hzz]
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        simp only [φ, hzz]
        split_ifs <;> first | (norm_num; done) | (exfalso; linarith)
      have h2 : ∑ a, P a j ≤ ∑ a, P a i := by
        refine sum_le_sum fun a _ => ?_
        simp only [P, hzz]
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        simp only [φ, hzz]
        split_ifs <;> first | (norm_num; done) | (exfalso; linarith)
      simp only [W]; linarith
    have hpair := block_pairing hz hproj W hW
    have hswap : ∑ i, (ζ i - z i) * W i
        = ∑ p : Fin (M + 1) × Fin (M + 1),
            P p.1 p.2 * (4 * (ζ p.1 - z p.1) - 4 * (ζ p.2 - z p.2)) := by
      exact swap_sum (fun i => ζ i - z i) P
    have hterm : ∀ a b : Fin (M + 1), a < b →
        max (2 * q * (z b - z a) - (x b - x a) ^ 2) 0
        ≤ (z b - z a) * max (2 * (q : ℝ) - 2 * ((b.val : ℝ) - a.val)) 0
          + P a b * (4 * (ζ a - z a) - 4 * (ζ b - z b)) := by
      intro a b hab
      have hu : 0 ≤ z b - z a := sub_nonneg.2 (hz hab.le)
      have hsq := sq_nonneg (x b - x a - 2 * (z b - z a))
      have hm := le_max_left (2 * (q : ℝ) - 2 * ((b.val : ℝ) - a.val)) 0
      have hm0 := le_max_right (2 * (q : ℝ) - 2 * ((b.val : ℝ) - a.val)) 0
      have hmu := mul_le_mul_of_nonneg_left hm hu
      simp only [P, φ, max_eq_left hu, hζ]
      split_ifs with h
      · refine max_le ?_ ?_
        · nlinarith
        · have := mul_nonneg hu (by linarith : (0:ℝ) ≤ 2 * q + 4 * (z b - z a) - 4 * (x b - x a))
          nlinarith
      · have := mul_nonneg hu (by linarith : (0:ℝ) ≤ 4 * (x b - x a) - (2 * q + 4 * (z b - z a)))
        have h3 := mul_nonneg hu hm0
        refine max_le ?_ ?_ <;> nlinarith
    have hPzero : ∀ a b : Fin (M + 1), ¬ a < b → P a b = 0 := by
      intro a b hab
      have : z b - z a ≤ 0 := sub_nonpos.2 (hz (not_lt.1 hab))
      simp [P, max_eq_right this]
    calc _ ≤ ∑ p ∈ univ.filter (fun p : Fin (M + 1) × Fin (M + 1) => p.1 < p.2),
          ((z p.2 - z p.1) * max (2 * (q : ℝ) - 2 * ((p.2.val : ℝ) - p.1.val)) 0
          + P p.1 p.2 * (4 * (ζ p.1 - z p.1) - 4 * (ζ p.2 - z p.2))) :=
          sum_le_sum fun p hp => hterm p.1 p.2 (mem_filter.1 hp).2
      _ = ∑ p ∈ univ.filter (fun p : Fin (M + 1) × Fin (M + 1) => p.1 < p.2),
            (z p.2 - z p.1) * max (2 * (q : ℝ) - 2 * ((p.2.val : ℝ) - p.1.val)) 0
          + ∑ i, (ζ i - z i) * W i := by
          rw [sum_add_distrib, hswap]
          congr 1
          refine sum_filter_of_ne fun p _ hp => ?_
          by_contra hlt
          exact hp (by rw [hPzero _ _ hlt, zero_mul])
      _ ≤ ∑ p ∈ univ.filter (fun p : Fin (M + 1) × Fin (M + 1) => p.1 < p.2),
            (z p.2 - z p.1) * max (2 * (q : ℝ) - 2 * ((p.2.val : ℝ) - p.1.val)) 0 := by
          linarith
      _ = ∑ k : Fin M, (z k.succ - z k.castSucc) *
            ∑ p : Fin (M + 1) × Fin (M + 1), (if p.1.val ≤ k.val ∧ k.val < p.2.val then
              max (2 * (q : ℝ) - 2 * ((p.2.val : ℝ) - p.1.val)) 0 else 0) := by
          simp_rw [mul_sum]
          rw [sum_comm, sum_filter]
          refine sum_congr rfl fun p _ => ?_
          split_ifs with h
          · rw [telescope z p.1 p.2 h.le, sum_mul]
            refine sum_congr rfl fun k _ => ?_
            split_ifs <;> simp
          · symm
            refine sum_eq_zero fun k _ => ?_
            rw [if_neg, mul_zero]
            have : p.2.val ≤ p.1.val := by exact_mod_cast not_lt.1 h
            omega
      _ ≤ ∑ k : Fin M, (z k.succ - z k.castSucc) * (q * ((q : ℝ) ^ 2 - 1) / 3) := by
          refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_
            (sub_nonneg.2 (hz (Fin.castSucc_lt_succ).le))
          rw [← sum_weight]
          exact level_weight M q k.val
      _ = _ := by
          rw [← sum_mul, mul_comm, telescope z 0 (Fin.last M) (Fin.zero_le _)]
          congr 1
          refine sum_congr rfl fun k _ => ?_
          simp

/-- **Interval inequality** (Proposition 3 of the note), for every `q`. -/
theorem interval_inequality_aux {M lam : ℕ} (q : ℕ) (x : Fin (M + 1) → ℝ) (hx : Monotone x)
    (F : Finset (Fin (M + 1) × Fin (M + 1))) (hF : ∀ p ∈ F, p.1 < p.2)
    (hcov : ∀ k : Fin M, lam ≤ (F.filter fun p => p.1.val ≤ k.val ∧ k.val < p.2.val).card)
    (hc : 0 ≤ (q : ℝ) * lam - q * ((q : ℝ) ^ 2 - 1) / 6) :
    ((q : ℝ) * lam - q * ((q : ℝ) ^ 2 - 1) / 6) * (x (Fin.last M) - x 0) ^ 2
      ≤ M * ∑ p ∈ F, (x p.2 - x p.1) ^ 2 := by
  classical
  -- normalised version
  have main : ∀ y : Fin (M + 1) → ℝ, Monotone y → y (Fin.last M) - y 0 = M →
      ((q : ℝ) * lam - q * ((q : ℝ) ^ 2 - 1) / 6) * M ≤ ∑ p ∈ F, (y p.2 - y p.1) ^ 2 := by
    intro y hy hyM
    obtain ⟨z, hz, hends, hall⟩ := all_pairs q y hy
    have h1 : ∑ p ∈ F, max (2 * q * (z p.2 - z p.1) - (y p.2 - y p.1) ^ 2) 0
        ≤ q * ((q : ℝ) ^ 2 - 1) / 3 * (z (Fin.last M) - z 0) := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => le_max_right _ _) hall
      intro p hp; simpa using hF p hp
    have h2 : ∑ p ∈ F, (2 * q * (z p.2 - z p.1) - (y p.2 - y p.1) ^ 2)
        ≤ ∑ p ∈ F, max (2 * q * (z p.2 - z p.1) - (y p.2 - y p.1) ^ 2) 0 :=
      sum_le_sum fun _ _ => le_max_left _ _
    have h3 : lam * (z (Fin.last M) - z 0) ≤ ∑ p ∈ F, (z p.2 - z p.1) := by
      rw [telescope z 0 (Fin.last M) (Fin.zero_le _), mul_sum,
        sum_congr rfl fun p hp => telescope z p.1 p.2 (hF p hp).le, sum_comm]
      refine sum_le_sum fun k _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      simp only [Fin.val_zero, Nat.zero_le, Fin.val_last, Fin.is_lt, and_self, if_true]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcov k)
        (sub_nonneg.2 (hz (Fin.castSucc_lt_succ).le))
    rw [sum_sub_distrib, ← mul_sum] at h2
    have hq : (0 : ℝ) ≤ 2 * q := by positivity
    have h4 := mul_le_mul_of_nonneg_left h3 hq
    have h5 : (M : ℝ) / 2 ≤ z (Fin.last M) - z 0 := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hc
    nlinarith
  rcases (hx (Fin.zero_le (Fin.last M))).eq_or_lt with h | h
  · rw [← h, sub_self]
    have : 0 ≤ ∑ p ∈ F, (x p.2 - x p.1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) M) this
    simpa using this
  · set D := x (Fin.last M) - x 0 with hD
    have hDpos : 0 < D := by simp only [hD]; linarith
    have hM : 0 < (M : ℝ) := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0; exact absurd h (lt_irrefl _)
      · exact_mod_cast h0
    have hs : 0 < M / D := by positivity
    have := main (fun i => M / D * x i) (fun i j hij => mul_le_mul_of_nonneg_left (hx hij) hs.le)
      (by rw [← mul_sub, ← hD]; field_simp)
    have e : ∑ p ∈ F, (M / D * x p.2 - M / D * x p.1) ^ 2
        = (M / D) ^ 2 * ∑ p ∈ F, (x p.2 - x p.1) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun p _ => by ring
    rw [e] at this
    have h7 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ D ^ 2 / M)
    have e1 : D ^ 2 / M * ((M / D) ^ 2 * ∑ p ∈ F, (x p.2 - x p.1) ^ 2)
        = M * ∑ p ∈ F, (x p.2 - x p.1) ^ 2 := by field_simp
    have e2 : D ^ 2 / M * (((q : ℝ) * lam - q * ((q : ℝ) ^ 2 - 1) / 6) * M)
        = ((q : ℝ) * lam - q * ((q : ℝ) ^ 2 - 1) / 6) * D ^ 2 := by field_simp
    rw [e1, e2] at h7
    exact h7


/-! ### The constant `c_λ` -/

/-- The `i`-th term (`i = 0, 1, 2, …`) of the sequence `1, 2, 2, 3, 3, 3, 4, 4, 4, 4, …`. -/
def term (i : ℕ) : ℕ := (Nat.sqrt (8 * i + 1) + 1) / 2

/-- `c_λ`: the sum of the first `λ` terms of `1, 2, 2, 3, 3, 3, …`. -/
def c (lam : ℕ) : ℕ := ∑ i ∈ range lam, term i

/-- `term i = l` exactly on a block of `l` consecutive indices, so each `l ≥ 1` occurs `l` times. -/
lemma term_eq {i l : ℕ} (h1 : l * l ≤ 2 * i + l) (h2 : 2 * i < l * l + l) : term i = l := by
  have hl : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; omega
    · exact h
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have a1 : 2 * m + 1 ≤ Nat.sqrt (8 * i + 1) := by
    rw [Nat.le_sqrt]; nlinarith
  have a2 : Nat.sqrt (8 * i + 1) < 2 * m + 3 := by
    rw [Nat.sqrt_lt]; nlinarith
  unfold term
  omega

example : (List.range 11).map term = [1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5] := by decide +kernel
example : (List.range 9).map c = [0, 1, 3, 5, 8, 11, 14, 18, 22] := by decide +kernel

lemma c_formula (lam : ℕ) : ∃ q : ℕ, q * q ≤ 2 * lam + q ∧ 2 * lam ≤ q * q + q ∧
    (c lam : ℝ) = (q : ℝ) * lam - q * ((q : ℝ) ^ 2 - 1) / 6 := by
  induction lam with
  | zero => exact ⟨0, by simp, by simp, by simp [c]⟩
  | succ n ih =>
    have key : ∃ q : ℕ, q * q ≤ 2 * n + q ∧ 2 * n < q * q + q ∧
        (c n : ℝ) = (q : ℝ) * n - q * ((q : ℝ) ^ 2 - 1) / 6 := by
      obtain ⟨q, h1, h2, h3⟩ := ih
      rcases h2.eq_or_lt with h | h
      · refine ⟨q + 1, by nlinarith, by nlinarith, ?_⟩
        have h' : 2 * (n : ℝ) = q * q + q := by exact_mod_cast h
        have h'' : (n : ℝ) = (q * q + q) / 2 := by linarith
        rw [h3, h'']; push_cast; ring
      · exact ⟨q, h1, h, h3⟩
    obtain ⟨q, h1, h2, h3⟩ := key
    refine ⟨q, by omega, ?_, ?_⟩
    · have hpar : Even (q * q + q) := by
        have := Nat.even_mul_succ_self q
        rwa [Nat.mul_succ] at this
      obtain ⟨r, hr⟩ := hpar
      omega
    · have : c (n + 1) = c n + q := by
        unfold c; rw [sum_range_succ, term_eq h1 h2]
      rw [this]; push_cast; rw [h3]; ring

lemma c_pos {lam : ℕ} (h : 0 < lam) : 0 < c lam := by
  have h0 : term 0 = 1 := by decide +kernel
  have := Finset.single_le_sum (f := term) (fun _ _ => Nat.zero_le _) (mem_range.2 h)
  unfold c; omega

/-- **Interval inequality** (Proposition 3 of the note). -/
theorem interval_inequality {M lam : ℕ} (x : Fin (M + 1) → ℝ) (hx : Monotone x)
    (F : Finset (Fin (M + 1) × Fin (M + 1))) (hF : ∀ p ∈ F, p.1 < p.2)
    (hcov : ∀ k : Fin M, lam ≤ (F.filter fun p => p.1.val ≤ k.val ∧ k.val < p.2.val).card) :
    (c lam : ℝ) * (x (Fin.last M) - x 0) ^ 2 ≤ M * ∑ p ∈ F, (x p.2 - x p.1) ^ 2 := by
  obtain ⟨q, -, -, h⟩ := c_formula lam
  rw [h]
  exact interval_inequality_aux q x hx F hF hcov (by rw [← h]; positivity)

/-! ### Graphs -/

open SimpleGraph Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `f` is an electrical potential for a unit current entering at `x` and leaving at `y`, when every
edge of `G` is a unit resistor: Kirchhoff's law `L f = δ_x - δ_y`. -/
def IsUnitPotential (x y : V) (f : V → ℝ) : Prop :=
  G.lapMatrix ℝ *ᵥ f = Pi.single x 1 - Pi.single y 1

variable {G}

omit [Fintype V] in
/-- Cut property of edge-connectivity, along an ordering of the vertices. -/
lemma cut_card {M lam : ℕ} (hG : G.IsEdgeConnected lam) (σ : Fin (M + 1) ≃ V) (k : Fin M) :
    lam ≤ ((univ.filter fun p : Fin (M + 1) × Fin (M + 1) =>
      p.1 < p.2 ∧ G.Adj (σ p.1) (σ p.2)).filter
        fun p => p.1.val ≤ k.val ∧ k.val < p.2.val).card := by
  by_contra! hlt
  set T := (univ.filter fun p : Fin (M + 1) × Fin (M + 1) =>
      p.1 < p.2 ∧ G.Adj (σ p.1) (σ p.2)).filter
        fun p => p.1.val ≤ k.val ∧ k.val < p.2.val with hT
  let S : Finset (Sym2 V) := T.image fun p => s(σ p.1, σ p.2)
  have hS : ((S : Set (Sym2 V))).encard < lam := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast lt_of_le_of_lt card_image_le hlt
  have hreach := hG (σ 0) (σ (Fin.last M)) hS
  have hinv : ∀ u v : V, (G.deleteEdges (S : Set (Sym2 V))).Walk u v →
      (σ.symm u).val ≤ k.val → (σ.symm v).val ≤ k.val := by
    intro u v w
    induction w with
    | nil => exact id
    | cons h _ ih =>
      rename_i a b _ _
      intro ha
      refine ih ?_
      by_contra hb
      rw [deleteEdges_adj] at h
      refine h.2 ?_
      simp only [S, coe_image, Set.mem_image]
      refine ⟨(σ.symm a, σ.symm b), ?_, by simp⟩
      simp only [hT, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        Equiv.apply_symm_apply]
      refine ⟨⟨?_, h.1⟩, ha, by omega⟩
      rw [Fin.lt_def]; omega
  obtain ⟨w⟩ := hreach
  have := hinv _ _ w (by simp)
  simp at this
  omega

omit [Fintype V] [DecidableEq V] in
/-- The energy of `f`, summed over edges in increasing order. -/
lemma energy_ordered {n : ℕ} (σ : Fin n ≃ V) (f : V → ℝ) [Fintype V] :
    (∑ i : V, ∑ j : V, if G.Adj i j then (f i - f j) ^ 2 else 0) / 2
      = ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj (σ p.1) (σ p.2)),
          (f (σ p.2) - f (σ p.1)) ^ 2 := by
  let h : Fin n × Fin n → ℝ := fun p =>
    if G.Adj (σ p.1) (σ p.2) then (f (σ p.1) - f (σ p.2)) ^ 2 else 0
  have h1 : (∑ i : V, ∑ j : V, if G.Adj i j then (f i - f j) ^ 2 else 0) = ∑ p, h p := by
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
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))]
    refine sum_congr rfl fun p _ => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, h, G.adj_comm (σ p.2)]
    split_ifs <;> first | rfl | ring
  have h4 : ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj (σ p.1) (σ p.2)),
      (f (σ p.2) - f (σ p.1)) ^ 2 = ∑ p, (if p.1 < p.2 then h p else 0) := by
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    simp only [h, ite_and]
    split_ifs <;> first | rfl | ring
  rw [h1, sum_congr rfl fun p _ => h2 p, sum_add_distrib, h3, h4]
  ring

/-- **Main theorem.** In a `λ`-edge-connected simple graph on `h` vertices in which every edge is a
unit resistor, the potential difference caused by a unit current from `x` to `y`, that is, the
effective resistance between `x` and `y`, satisfies `c_λ · R ≤ h - 1`. -/
theorem resistance_mul_le {lam : ℕ} (hG : G.IsEdgeConnected lam) {x y : V} {f : V → ℝ}
    (hf : IsUnitPotential G x y f) :
    (c lam : ℝ) * (f x - f y) ≤ Fintype.card V - 1 := by
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card V = M + 1 := ⟨Fintype.card V - 1, by omega⟩
  let e : Fin (M + 1) ≃ V := (Fintype.equivFinOfCardEq hM).symm
  let σ : Fin (M + 1) ≃ V := (Tuple.sort (f ∘ e)).trans e
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort (f ∘ e)
  have hint := interval_inequality (lam := lam) (f ∘ σ) hmono
    (univ.filter fun p : Fin (M + 1) × Fin (M + 1) => p.1 < p.2 ∧ G.Adj (σ p.1) (σ p.2))
    (fun p hp => (mem_filter.1 hp).2.1) (cut_card hG σ)
  simp only [Function.comp_apply] at hint
  rw [← energy_ordered σ f, ← lapMatrix_toLinearMap₂', toLinearMap₂'_apply', hf] at hint
  have hE : f ⬝ᵥ (Pi.single x 1 - Pi.single y 1) = f x - f y := by
    simp [dotProduct_sub]
  rw [hE] at hint
  have hx : f x ≤ f (σ (Fin.last M)) := by
    have := hmono (Fin.le_last (σ.symm x)); simpa using this
  have hy : f (σ 0) ≤ f y := by
    have := hmono (Fin.zero_le (σ.symm y)); simpa using this
  have hc : (0 : ℝ) ≤ c lam := Nat.cast_nonneg _
  have hMr : ((Fintype.card V : ℕ) : ℝ) - 1 = M := by rw [hM]; push_cast; ring
  rw [hMr]
  rcases le_or_gt (f x - f y) 0 with hR | hR
  · exact (mul_nonpos_of_nonneg_of_nonpos hc hR).trans (Nat.cast_nonneg _)
  · have hsq : (f x - f y) ^ 2 ≤ (f (σ (Fin.last M)) - f (σ 0)) ^ 2 :=
      pow_le_pow_left₀ hR.le (by linarith) 2
    have h1 := (mul_le_mul_of_nonneg_left hsq hc).trans hint
    refine le_of_mul_le_mul_right ?_ hR
    nlinarith

/-- A unit potential exists in every connected graph. -/
theorem exists_isUnitPotential (hG : G.Connected) (x y : V) : ∃ f, IsUnitPotential G x y f := by
  classical
  let L := Matrix.toLin' (G.lapMatrix ℝ)
  let s : (V → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have hs : ∀ g, s g = ∑ i, g i := fun g => by simp [s]
  have hle : LinearMap.range L ≤ LinearMap.ker s := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker, hs, toLin'_apply]
    have h1 : (fun _ => (1 : ℝ)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ g) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, (G.isSymm_lapMatrix (R := ℝ)).eq,
        lapMatrix_mulVec_const_eq_zero, zero_dotProduct]
    simpa [dotProduct] using h1
  have hker : Module.finrank ℝ (LinearMap.ker L) = 1 := by
    rw [← card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
    have this_1 := hG.preconnected.subsingleton_connectedComponent
    have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk x⟩
    exact le_antisymm (Fintype.card_le_one_iff_subsingleton.2 this_1) Fintype.card_pos
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 := LinearMap.finrank_range_add_finrank_ker s
  have hsurj : Module.finrank ℝ (LinearMap.range s) = 1 := by
    have : LinearMap.range s = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro r
      exact ⟨Pi.single x r, by rw [hs]; simp⟩
    rw [this]; simp
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hmem : (Pi.single x 1 - Pi.single y 1 : V → ℝ) ∈ LinearMap.ker s := by
    rw [LinearMap.mem_ker, hs]; simp
  rw [← heq] at hmem
  obtain ⟨f, hf⟩ := hmem
  exact ⟨f, by unfold IsUnitPotential; simpa [L, toLin'_apply] using hf⟩

/-- The potential difference does not depend on the choice of the potential. -/
theorem IsUnitPotential.sub_eq (hG : G.Connected) {x y : V} {f g : V → ℝ}
    (hf : IsUnitPotential G x y f) (hg : IsUnitPotential G x y g) : f x - f y = g x - g y := by
  have h : G.lapMatrix ℝ *ᵥ (f - g) = 0 := by
    rw [mulVec_sub]; unfold IsUnitPotential at hf hg; rw [hf, hg, sub_self]
  rw [lapMatrix_mulVec_eq_zero_iff_forall_reachable] at h
  have := h x y (hG.preconnected x y)
  simp only [Pi.sub_apply] at this
  linarith

open Classical in
variable (G) in
/-- Effective resistance between `x` and `y` (junk value `0` if there is no unit potential). -/
noncomputable def effectiveResistance (x y : V) : ℝ :=
  if h : ∃ f, IsUnitPotential G x y f then h.choose x - h.choose y else 0

theorem effectiveResistance_eq (hG : G.Connected) {x y : V} {f : V → ℝ}
    (hf : IsUnitPotential G x y f) : effectiveResistance G x y = f x - f y := by
  have h : ∃ f, IsUnitPotential G x y f := ⟨f, hf⟩
  rw [effectiveResistance, dif_pos h]
  exact h.choose_spec.sub_eq hG hf

/-- **Theorem 1 of the note**: `R_{xy} ≤ (h - 1) / c_λ`. -/
theorem effectiveResistance_le {lam : ℕ} (hlam : 0 < lam) (hG : G.IsEdgeConnected lam) (x y : V) :
    effectiveResistance G x y ≤ (Fintype.card V - 1) / c lam := by
  have : Nonempty V := ⟨x⟩
  have hconn := hG.connected hlam.ne'
  obtain ⟨f, hf⟩ := exists_isUnitPotential hconn x y
  rw [effectiveResistance_eq hconn hf, le_div_iff₀ (by exact_mod_cast c_pos hlam), mul_comm]
  exact resistance_mul_le hG hf

end ResistanceBound

#print axioms ResistanceBound.interval_inequality
#print axioms ResistanceBound.effectiveResistance_le
