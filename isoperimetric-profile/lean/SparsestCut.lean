import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# The spectral gap is at least `2 σ / n` for the uniform sparsest cut `σ`

`spectral_gap`: if every cut of a weighted graph on `n` vertices has weight at least
`σ |S| (n - |S|) / n`, then `(2 σ / n) ∑ f v ^ 2 ≤ ∑_{u,v} w u v (f u - f v) ^ 2 / 2` for all `f`
with `∑ f v = 0`, so the second Laplacian eigenvalue is at least `2 σ / n`.
`chain_gap`: a reversible Markov chain with `n` states and conductance `h` has spectral gap at least
`h / (n - 1)`.

The proof and the code were written with Claude (Anthropic).
-/

open Finset

noncomputable section
namespace SparsestCut

/-- the step `l → l + 1` lies between `i` and `j` -/
def btw (l i j : ℕ) : ℝ := (if i ≤ l ∧ l < j then 1 else 0) + if j ≤ l ∧ l < i then 1 else 0

theorem btw_comm (l i j : ℕ) : btw l i j = btw l j i := by unfold btw; ring

theorem sum_btw {n i j : ℕ} (hij : i ≤ j) (hj : j < n) (a : ℕ → ℝ) :
    ∑ l ∈ range n, btw l i j * a l = ∑ l ∈ Ico i j, a l := by
  have h : ∀ l ∈ range n, btw l i j * a l = if l ∈ Ico i j then a l else 0 := by
    intro l _
    have : ¬ (j ≤ l ∧ l < i) := by omega
    unfold btw; rw [if_neg this, add_zero]
    by_cases h : i ≤ l ∧ l < j
    · rw [if_pos h, if_pos (mem_Ico.mpr h), one_mul]
    · rw [if_neg h, if_neg (fun h' => h (mem_Ico.mp h')), zero_mul]
  rw [sum_congr rfl h, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext l; simp only [mem_filter, mem_range, mem_Ico]; omega

/-- squares of sums of non-negative steps -/
theorem sq_bounds (F : ℕ → ℝ) (hF : ∀ l, F l ≤ F (l + 1)) {n i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    ∑ l ∈ range n, btw l i j * (F (l + 1) - F l) ^ 2 ≤ (F i - F j) ^ 2 ∧
    (F i - F j) ^ 2 ≤ ((j : ℝ) - i) * ∑ l ∈ range n, btw l i j * (F (l + 1) - F l) ^ 2 := by
  rw [sum_btw hij hj]
  have t : ∑ l ∈ Ico i j, (F (l + 1) - F l) = F j - F i := sum_Ico_sub F hij
  have e : (F i - F j) ^ 2 = (∑ l ∈ Ico i j, (F (l + 1) - F l)) ^ 2 := by rw [t]; ring
  rw [e]
  constructor
  · exact sum_sq_le_sq_sum_of_nonneg fun l _ => sub_nonneg.mpr (hF l)
  · have h := sq_sum_le_card_mul_sum_sq (s := Ico i j) (f := fun l => F (l + 1) - F l)
    rwa [Nat.card_Ico, Nat.cast_sub hij] at h

theorem sq_bounds' (F : ℕ → ℝ) (hF : ∀ l, F l ≤ F (l + 1)) {n i j : ℕ} (hi : i < n) (hj : j < n) :
    ∑ l ∈ range n, btw l i j * (F (l + 1) - F l) ^ 2 ≤ (F i - F j) ^ 2 ∧
    (F i - F j) ^ 2 ≤ |(j : ℝ) - i| * ∑ l ∈ range n, btw l i j * (F (l + 1) - F l) ^ 2 := by
  rcases le_total i j with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]; exact sq_bounds F hF h hj
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    have := sq_bounds F hF h hi
    simp only [btw_comm _ i j]
    rw [show (F i - F j) ^ 2 = (F j - F i) ^ 2 by ring, neg_sub]; exact this

/-- `∑_{i ≤ l < j} (j - i) = (l + 1) (n - l - 1) n / 2` -/
theorem count (n l : ℕ) (hl : l < n) :
    ∑ i ∈ range n, ∑ j ∈ range n, |(j : ℝ) - i| * btw l i j = (l + 1) * (n - (l + 1)) * n := by
  have g : ∀ m : ℕ, ∑ i ∈ range m, (i : ℝ) = m * (m - 1) / 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have half : ∑ i ∈ range n, ∑ j ∈ range n, ((j : ℝ) - i) * (if i ≤ l ∧ l < j then 1 else 0)
      = (l + 1) * (n - (l + 1)) * n / 2 := by
    have h1 : ∀ i ∈ range n, ∑ j ∈ range n, ((j : ℝ) - i) * (if i ≤ l ∧ l < j then 1 else 0)
        = if i < l + 1 then ∑ j ∈ Ico (l + 1) n, ((j : ℝ) - i) else 0 := by
      intro i _
      by_cases hi : i < l + 1
      · rw [if_pos hi, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (l + 1)) hl]
        rw [sum_eq_zero, zero_add]
        · refine sum_congr rfl fun j hj => ?_
          have := mem_Ico.mp hj
          rw [if_pos (by omega), mul_one]
        · intro j hj; have := mem_Ico.mp hj; rw [if_neg (by omega), mul_zero]
      · rw [if_neg hi]; exact sum_eq_zero fun j _ => by rw [if_neg (by omega), mul_zero]
    rw [sum_congr rfl h1, ← sum_filter]
    have h2 : (range n).filter (fun i => i < l + 1) = range (l + 1) := by
      ext i; simp only [mem_filter, mem_range]; omega
    rw [h2]
    have h3 : ∑ j ∈ Ico (l + 1) n, (j : ℝ) = n * (n - 1) / 2 - (l + 1) * l / 2 := by
      rw [sum_Ico_eq_sub _ hl, g, g]; push_cast; ring
    have h4 : ((n - (l + 1) : ℕ) : ℝ) = n - (l + 1) := by rw [Nat.cast_sub hl]; push_cast; ring
    simp only [sum_sub_distrib, sum_const, Nat.card_Ico, card_range, nsmul_eq_mul, h3]
    rw [← mul_sum, g, h4]; push_cast; ring
  have split : ∀ i j : ℕ, |(j : ℝ) - i| * btw l i j
      = ((j : ℝ) - i) * (if i ≤ l ∧ l < j then 1 else 0) + ((i : ℝ) - j) * (if j ≤ l ∧ l < i then 1 else 0) := by
    intro i j
    unfold btw
    by_cases h1 : i ≤ l ∧ l < j
    · have h2 : ¬ (j ≤ l ∧ l < i) := by omega
      have : (i : ℝ) ≤ j := Nat.cast_le.mpr (by omega)
      rw [if_pos h1, if_neg h2, abs_of_nonneg (sub_nonneg.mpr this)]; ring
    · by_cases h2 : j ≤ l ∧ l < i
      · have : (j : ℝ) ≤ i := Nat.cast_le.mpr (by omega)
        rw [if_neg h1, if_pos h2, abs_of_nonpos (sub_nonpos.mpr this)]; ring
      · rw [if_neg h1, if_neg h2]; ring
  simp only [split, sum_add_distrib]
  rw [half, sum_comm, half]; ring

/-- The case of a monotone function on `Fin n`. -/
theorem gap_mono {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ u v, 0 ≤ w u v) (hs : ∀ u v, w u v = w v u)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hcut : ∀ S : Finset (Fin n), σ * (S.card * (n - S.card)) / n ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v)
    (f : Fin n → ℝ) (hf : Monotone f) (h0 : ∑ v, f v = 0) :
    2 * σ / n * ∑ v, f v ^ 2 ≤ (∑ u, ∑ v, w u v * (f u - f v) ^ 2) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let F : ℕ → ℝ := fun i => f ⟨min i (n - 1), by omega⟩
  have hF : ∀ l, F l ≤ F (l + 1) := fun l => hf (by simp only [Fin.mk_le_mk]; omega)
  have Ff : ∀ u : Fin n, F u = f u := fun u => by
    simp only [F]; congr 1; ext; simp only; have := u.2; omega
  let G : ℕ → ℝ := fun l => (F (l + 1) - F l) ^ 2
  have G0 : ∀ l, 0 ≤ G l := fun l => sq_nonneg _
  -- lower bound for the energy
  have low : 2 * ∑ l ∈ range n, G l * (σ * ((l + 1) * (n - (l + 1))) / n)
      ≤ ∑ u, ∑ v, w u v * (f u - f v) ^ 2 := by
    have a1 : ∑ u, ∑ v, w u v * ∑ l ∈ range n, btw l u v * G l ≤ ∑ u, ∑ v, w u v * (f u - f v) ^ 2 :=
      sum_le_sum fun u _ => sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (by rw [← Ff u, ← Ff v]; exact (sq_bounds' F hF u.2 v.2).1) (hw u v)
    refine le_trans ?_ a1
    have a2 : ∑ u : Fin n, ∑ v : Fin n, w u v * ∑ l ∈ range n, btw l u v * G l
        = ∑ l ∈ range n, G l * ∑ u : Fin n, ∑ v : Fin n, w u v * btw l u v := by
      simp only [mul_sum]
      rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    rw [a2, mul_sum]
    refine sum_le_sum fun l hl => ?_
    have hl' := mem_range.mp hl
    let S : Finset (Fin n) := univ.filter fun u => (u : ℕ) ≤ l
    have cS : S.card = l + 1 := by
      have : S = (univ.filter fun u : Fin n => (u : ℕ) < l + 1) := by ext u; simp [S]
      rw [this, Fin.card_filter_val_lt]; omega
    have half : ∑ u : Fin n, ∑ v : Fin n, w u v * (if (u : ℕ) ≤ l ∧ l < v then 1 else 0)
        = ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v := by
      rw [sum_filter]
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : (u : ℕ) ≤ l
      · rw [if_pos hu]
        have : Sᶜ = univ.filter fun v : Fin n => l < (v : ℕ) := by ext v; simp [S]
        rw [this, sum_filter]
        exact sum_congr rfl fun v _ => by simp [hu]
      · rw [if_neg hu]; exact sum_eq_zero fun v _ => by simp [hu]
    have both : ∑ u : Fin n, ∑ v : Fin n, w u v * btw l u v = 2 * ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v := by
      have sw : ∑ u : Fin n, ∑ v : Fin n, w u v * (if (v : ℕ) ≤ l ∧ l < u then 1 else 0)
          = ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v := by
        rw [← half, sum_comm]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hs v u]
      simp only [btw, mul_add, sum_add_distrib]; rw [half, sw]; ring
    have hc := hcut S
    rw [cS] at hc; push_cast at hc
    rw [both]
    have := mul_le_mul_of_nonneg_left hc (G0 l)
    linarith
  -- upper bound for the variance
  have up : 2 * n * ∑ v, f v ^ 2 ≤ ∑ l ∈ range n, G l * ((l + 1) * (n - (l + 1)) * n) := by
    have b1 : ∑ u, ∑ v, (f u - f v) ^ 2 = 2 * n * ∑ v, f v ^ 2 := by
      have : ∑ u, ∑ v, (f u - f v) ^ 2
          = ∑ u : Fin n, ∑ _v : Fin n, f u ^ 2 - 2 * ((∑ u, f u) * ∑ v, f v) + ∑ _u : Fin n, ∑ v, f v ^ 2 := by
        rw [sum_mul_sum, mul_sum]
        simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      rw [this, h0]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]; ring
    rw [← b1]
    have b2 : ∑ u : Fin n, ∑ v : Fin n, (f u - f v) ^ 2
        ≤ ∑ u : Fin n, ∑ v : Fin n, |((v : ℕ) : ℝ) - (u : ℕ)| * ∑ l ∈ range n, btw l u v * G l :=
      sum_le_sum fun u _ => sum_le_sum fun v _ => by
        rw [← Ff u, ← Ff v]; exact (sq_bounds' F hF u.2 v.2).2
    refine le_trans b2 (le_of_eq ?_)
    have b3 : ∑ u : Fin n, ∑ v : Fin n, |((v : ℕ) : ℝ) - (u : ℕ)| * ∑ l ∈ range n, btw l u v * G l
        = ∑ l ∈ range n, G l * ∑ u : Fin n, ∑ v : Fin n, |((v : ℕ) : ℝ) - (u : ℕ)| * btw l u v := by
      simp only [mul_sum]
      rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    rw [b3]
    refine sum_congr rfl fun l hl => ?_
    rw [← count n l (mem_range.mp hl)]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, |(j : ℝ) - i| * btw l i j) n]
    exact sum_congr rfl fun u _ => Fin.sum_univ_eq_sum_range (fun j => |(j : ℝ) - (u : ℕ)| * btw l u j) n
  have key : 2 * ∑ l ∈ range n, G l * (σ * ((l + 1) * (n - (l + 1))) / n)
      = 2 * σ / n ^ 2 * ∑ l ∈ range n, G l * ((l + 1) * (n - (l + 1)) * n) := by
    simp only [mul_sum]
    exact sum_congr rfl fun l _ => by field_simp
  have c0 : 0 ≤ 2 * σ / (n : ℝ) ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left up c0
  rw [← key] at h1
  have h2 : 2 * σ / (n : ℝ) ^ 2 * (2 * n * ∑ v, f v ^ 2) = 2 * (2 * σ / n * ∑ v, f v ^ 2) := by
    field_simp
  linarith

theorem map_compl_equiv_aux {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β)
    (S : Finset α) : Sᶜ.map e.toEmbedding = (S.map e.toEmbedding)ᶜ := by
  ext x; simp only [mem_map, mem_compl, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, hy, rfl⟩ ⟨z, hz, h⟩; exact hy (e.injective h ▸ hz)
  · intro h; exact ⟨e.symm x, fun hx => h ⟨_, hx, e.apply_symm_apply x⟩, e.apply_symm_apply x⟩

/-- **The spectral gap is at least `2 σ / n`.** -/
theorem spectral_gap {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (hw : ∀ u v, 0 ≤ w u v)
    (hs : ∀ u v, w u v = w v u) {σ : ℝ} (hσ : 0 ≤ σ)
    (hcut : ∀ S : Finset V,
      σ * (S.card * (Fintype.card V - S.card)) / Fintype.card V ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v)
    (f : V → ℝ) (h0 : ∑ v, f v = 0) :
    2 * σ / Fintype.card V * ∑ v, f v ^ 2 ≤ (∑ u, ∑ v, w u v * (f u - f v) ^ 2) / 2 := by
  let e₀ := (Fintype.equivFin V).symm
  let e : Fin (Fintype.card V) ≃ V := (Tuple.sort (f ∘ e₀)).trans e₀
  have hm : Monotone (f ∘ e) := Tuple.monotone_sort (f ∘ e₀)
  have h := gap_mono (fun u v => w (e u) (e v)) (fun u v => hw _ _) (fun u v => hs _ _) hσ
    (fun S => by
      have := hcut (S.map e.toEmbedding)
      rw [card_map, ← map_compl_equiv_aux e S] at this
      simpa only [sum_map, Equiv.coe_toEmbedding] using this)
    (f ∘ e) hm (by rw [← h0]; exact e.sum_comp f)
  have t1 : ∑ v, (f ∘ e) v ^ 2 = ∑ v, f v ^ 2 := e.sum_comp fun v => f v ^ 2
  have t2 : ∑ u, ∑ v, w (e u) (e v) * ((f ∘ e) u - (f ∘ e) v) ^ 2 = ∑ u, ∑ v, w u v * (f u - f v) ^ 2 := by
    rw [← e.sum_comp fun u => ∑ v, w u v * (f u - f v) ^ 2]
    exact sum_congr rfl fun u _ => e.sum_comp fun v => w (e u) v * (f (e u) - f v) ^ 2
  rwa [t1, t2] at h

/-! ## General measures: the gap of a Markov chain is at least `h / (n - 1)` -/

/-- the first `l + 1` elements of `Fin n` -/
def low {n : ℕ} (l : ℕ) : Finset (Fin n) := univ.filter fun u => (u : ℕ) ≤ l

theorem sum_low {n : ℕ} (w : Fin n → Fin n → ℝ) (hs : ∀ u v, w u v = w v u) (l : ℕ) :
    ∑ u : Fin n, ∑ v : Fin n, w u v * btw l u v = 2 * ∑ u ∈ low l, ∑ v ∈ (low l)ᶜ, w u v := by
  have half : ∑ u : Fin n, ∑ v : Fin n, w u v * (if (u : ℕ) ≤ l ∧ l < v then 1 else 0)
      = ∑ u ∈ low l, ∑ v ∈ (low l)ᶜ, w u v := by
    rw [low, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : (u : ℕ) ≤ l
    · rw [if_pos hu]
      have : (univ.filter fun u : Fin n => (u : ℕ) ≤ l)ᶜ = univ.filter fun v : Fin n => l < (v : ℕ) := by
        ext v; simp
      rw [this, sum_filter]
      exact sum_congr rfl fun v _ => by simp [hu]
    · rw [if_neg hu]; exact sum_eq_zero fun v _ => by simp [hu]
  have sw : ∑ u : Fin n, ∑ v : Fin n, w u v * (if (v : ℕ) ≤ l ∧ l < u then 1 else 0)
      = ∑ u ∈ low l, ∑ v ∈ (low l)ᶜ, w u v := by
    rw [← half, sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hs v u]
  simp only [btw, mul_add, sum_add_distrib]; rw [half, sw]; ring

theorem btw_sq (l i j : ℕ) : btw l i j ^ 2 = btw l i j := by
  unfold btw
  by_cases h1 : i ≤ l ∧ l < j
  · rw [if_pos h1, if_neg (by omega)]; norm_num
  · by_cases h2 : j ≤ l ∧ l < i
    · rw [if_neg h1, if_pos h2]; norm_num
    · rw [if_neg h1, if_neg h2]; norm_num

theorem abs_diff (F : ℕ → ℝ) {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (F i - F j) ^ 2 = (∑ l ∈ range n, btw l i j * (F (l + 1) - F l)) ^ 2 := by
  rcases le_total i j with h | h
  · rw [sum_btw h hj, sum_Ico_sub F h]; ring
  · simp only [btw_comm _ i j]; rw [sum_btw h hi, sum_Ico_sub F h]

theorem chain_mono {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ u v, 0 ≤ w u v) (hs : ∀ u v, w u v = w v u)
    (π : Fin n → ℝ) (hπ : ∀ u, 0 ≤ π u) (hπ1 : ∑ u, π u = 1) {σ : ℝ} (hσ : 0 ≤ σ)
    (hcut : ∀ S : Finset (Fin n), σ * ((∑ u ∈ S, π u) * ∑ u ∈ Sᶜ, π u) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v)
    (f : Fin n → ℝ) (hf : Monotone f) (h0 : ∑ v, π v * f v = 0) :
    σ * ∑ v, π v * f v ^ 2 ≤ (n - 1) * ((∑ u, ∑ v, w u v * (f u - f v) ^ 2) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hπ1
  let F : ℕ → ℝ := fun i => f ⟨min i (n - 1), by omega⟩
  have hF : ∀ l, F l ≤ F (l + 1) := fun l => hf (by simp only [Fin.mk_le_mk]; omega)
  have Ff : ∀ u : Fin n, F u = f u := fun u => by
    simp only [F]; congr 1; ext; simp only; have := u.2; omega
  let g : ℕ → ℝ := fun l => F (l + 1) - F l
  have g0 : ∀ l, 0 ≤ g l := fun l => sub_nonneg.mpr (hF l)
  let a : ℕ → ℝ := fun l => (∑ u ∈ low (n := n) l, π u) * ∑ u ∈ (low (n := n) l)ᶜ, π u
  have a0 : ∀ l, 0 ≤ a l := fun l => mul_nonneg (sum_nonneg fun u _ => hπ u) (sum_nonneg fun u _ => hπ u)
  have ha : ∀ l, ∑ u : Fin n, ∑ v : Fin n, π u * π v * btw l u v = 2 * a l := fun l => by
    rw [sum_low (fun u v => π u * π v) (fun u v => mul_comm _ _) l]
    simp only [a, sum_mul_sum]
  -- energy
  have lowE : 2 * ∑ l ∈ range n, g l ^ 2 * (σ * a l) ≤ ∑ u, ∑ v, w u v * (f u - f v) ^ 2 := by
    have a1 : ∑ u, ∑ v, w u v * ∑ l ∈ range n, btw l u v * g l ^ 2 ≤ ∑ u, ∑ v, w u v * (f u - f v) ^ 2 :=
      sum_le_sum fun u _ => sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (by rw [← Ff u, ← Ff v]; exact (sq_bounds' F hF u.2 v.2).1) (hw u v)
    refine le_trans ?_ a1
    have a2 : ∑ u : Fin n, ∑ v : Fin n, w u v * ∑ l ∈ range n, btw l u v * g l ^ 2
        = ∑ l ∈ range n, g l ^ 2 * ∑ u : Fin n, ∑ v : Fin n, w u v * btw l u v := by
      simp only [mul_sum]
      rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    rw [a2, mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [sum_low w hs l]
    have := mul_le_mul_of_nonneg_left (hcut (low l)) (sq_nonneg (g l))
    simp only [a]; linarith
  -- variance
  have var : ∑ u, ∑ v, π u * π v * (f u - f v) ^ 2 = 2 * ∑ v, π v * f v ^ 2 := by
    have : ∑ u, ∑ v, π u * π v * (f u - f v) ^ 2 = (∑ u, π u * f u ^ 2) * ∑ v, π v
        - 2 * ((∑ u, π u * f u) * ∑ v, π v * f v) + (∑ u, π u) * ∑ v, π v * f v ^ 2 := by
      rw [sum_mul_sum, sum_mul_sum, sum_mul_sum, mul_sum]
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    rw [this, h0, hπ1]; ring
  -- Cauchy-Schwarz for the pairs of steps
  have cs : ∀ l l', ∑ u : Fin n, ∑ v : Fin n, π u * π v * (btw l u v * btw l' u v)
      ≤ 2 * (Real.sqrt (a l) * Real.sqrt (a l')) := by
    intro l l'
    have c := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n × Fin n))
      (fun p => Real.sqrt (π p.1 * π p.2) * btw l p.1 p.2) (fun p => Real.sqrt (π p.1 * π p.2) * btw l' p.1 p.2)
    have sq : ∀ p : Fin n × Fin n, Real.sqrt (π p.1 * π p.2) ^ 2 = π p.1 * π p.2 := fun p =>
      Real.sq_sqrt (mul_nonneg (hπ _) (hπ _))
    have e1 : ∀ m, ∑ p : Fin n × Fin n, (Real.sqrt (π p.1 * π p.2) * btw m p.1 p.2) ^ 2 = 2 * a m := fun m => by
      rw [← ha m, Fintype.sum_prod_type]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [mul_pow, sq (u, v), btw_sq]
    have e2 : ∑ p : Fin n × Fin n, (Real.sqrt (π p.1 * π p.2) * btw l p.1 p.2) * (Real.sqrt (π p.1 * π p.2) * btw l' p.1 p.2)
        = ∑ u : Fin n, ∑ v : Fin n, π u * π v * (btw l u v * btw l' u v) := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
        have := sq (u, v); simp only at this ⊢; linear_combination (btw l u v * btw l' u v) * this
    rw [e1, e1, e2] at c
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc _ ≤ 2 * a l * (2 * a l') := c
      _ = (2 * (Real.sqrt (a l) * Real.sqrt (a l'))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (a0 l), Real.sq_sqrt (a0 l')]; ring
  have an : a (n - 1) = 0 := by
    have : (low (n := n) (n - 1))ᶜ = ∅ := by
      ext u; simp only [low, mem_compl, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_not]
      have := u.2; omega
    simp [a, this]
  have up : ∑ v, π v * f v ^ 2 ≤ (n - 1) * ∑ l ∈ range n, a l * g l ^ 2 := by
    have d1 : ∑ u, ∑ v, π u * π v * (f u - f v) ^ 2
        = ∑ l ∈ range n, ∑ l' ∈ range n, g l * g l' * ∑ u : Fin n, ∑ v : Fin n, π u * π v * (btw l u v * btw l' u v) := by
      have : ∀ u v : Fin n, π u * π v * (f u - f v) ^ 2
          = ∑ l ∈ range n, ∑ l' ∈ range n, g l * g l' * (π u * π v * (btw l u v * btw l' u v)) := by
        intro u v
        rw [← Ff u, ← Ff v, abs_diff F u.2 v.2, pow_two, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun l' _ => by simp only [g]; ring
      simp only [this, mul_sum]
      rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
    have d2 : ∑ u, ∑ v, π u * π v * (f u - f v) ^ 2 ≤ 2 * (∑ l ∈ range n, Real.sqrt (a l) * g l) ^ 2 := by
      rw [d1, pow_two, sum_mul_sum, mul_sum]
      refine sum_le_sum fun l _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun l' _ => ?_
      have := mul_le_mul_of_nonneg_left (cs l l') (mul_nonneg (g0 l) (g0 l'))
      linarith
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at an
    have d3 : (∑ l ∈ range (m + 1), Real.sqrt (a l) * g l) ^ 2 ≤ m * ∑ l ∈ range (m + 1), a l * g l ^ 2 := by
      rw [sum_range_succ, sum_range_succ, an, Real.sqrt_zero, zero_mul, zero_mul, add_zero, add_zero]
      have := sq_sum_le_card_mul_sum_sq (s := range m) (f := fun l => Real.sqrt (a l) * g l)
      rw [card_range] at this
      refine le_trans this (le_of_eq ?_)
      congr 1
      exact sum_congr rfl fun l _ => by rw [mul_pow, Real.sq_sqrt (a0 l)]
    rw [var] at d2
    push_cast; linarith
  have n1 : (0 : ℝ) ≤ n - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have e : ∑ l ∈ range n, g l ^ 2 * (σ * a l) = σ * ∑ l ∈ range n, a l * g l ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  rw [e] at lowE
  have k1 := mul_le_mul_of_nonneg_left up hσ
  have k2 := mul_le_mul_of_nonneg_left lowE n1
  linarith

/-- **The gap of a reversible Markov chain with `n` states is at least `h / (n - 1)`.**
`w u v = π u * P u v` is the flow, `h` the conductance, `f` any function with mean `0`. -/
theorem chain_gap {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (hw : ∀ u v, 0 ≤ w u v)
    (hs : ∀ u v, w u v = w v u) (π : V → ℝ) (hπ : ∀ u, 0 ≤ π u) (hπ1 : ∑ u, π u = 1) {h : ℝ} (hh : 0 ≤ h)
    (hcut : ∀ S : Finset V, h * min (∑ u ∈ S, π u) (∑ u ∈ Sᶜ, π u) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v)
    (f : V → ℝ) (h0 : ∑ v, π v * f v = 0) :
    h * ∑ v, π v * f v ^ 2 ≤ (Fintype.card V - 1) * ((∑ u, ∑ v, w u v * (f u - f v) ^ 2) / 2) := by
  let e₀ := (Fintype.equivFin V).symm
  let e : Fin (Fintype.card V) ≃ V := (Tuple.sort (f ∘ e₀)).trans e₀
  have hm : Monotone (f ∘ e) := Tuple.monotone_sort (f ∘ e₀)
  have hcut' : ∀ S : Finset V, h * ((∑ u ∈ S, π u) * ∑ u ∈ Sᶜ, π u) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v := by
    intro S
    refine le_trans (mul_le_mul_of_nonneg_left (le_min ?_ ?_) hh) (hcut S)
    all_goals
      have a : 0 ≤ ∑ u ∈ S, π u := sum_nonneg fun u _ => hπ u
      have b : 0 ≤ ∑ u ∈ Sᶜ, π u := sum_nonneg fun u _ => hπ u
      have c : ∑ u ∈ S, π u + ∑ u ∈ Sᶜ, π u = 1 := by rw [sum_add_sum_compl, hπ1]
      nlinarith
  have k := chain_mono (fun u v => w (e u) (e v)) (fun u v => hw _ _) (fun u v => hs _ _) (π ∘ e)
    (fun u => hπ _) (by rw [← hπ1]; exact e.sum_comp π) hh
    (fun S => by
      have := hcut' (S.map e.toEmbedding)
      rw [← map_compl_equiv_aux e S] at this
      simpa only [sum_map, Equiv.coe_toEmbedding, Function.comp] using this)
    (f ∘ e) hm (by rw [← h0]; exact e.sum_comp fun v => π v * f v)
  have t1 : ∑ v, (π ∘ e) v * (f ∘ e) v ^ 2 = ∑ v, π v * f v ^ 2 := e.sum_comp fun v => π v * f v ^ 2
  have t2 : ∑ u, ∑ v, w (e u) (e v) * ((f ∘ e) u - (f ∘ e) v) ^ 2 = ∑ u, ∑ v, w u v * (f u - f v) ^ 2 := by
    rw [← e.sum_comp fun u => ∑ v, w u v * (f u - f v) ^ 2]
    exact sum_congr rfl fun u _ => e.sum_comp fun v => w (e u) v * (f (e u) - f v) ^ 2
  rwa [t1, t2] at k

end SparsestCut

#print axioms SparsestCut.spectral_gap
#print axioms SparsestCut.chain_gap
