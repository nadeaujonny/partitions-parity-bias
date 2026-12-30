import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

open Finset Matrix

noncomputable section

/-!
# Pairs of Laplacian eigenvalues

`hM.eigenvalues₀ i` is the `i`-th largest eigenvalue of a Hermitian matrix, counted from `0`, and
`i.rev` is the index of the `i`-th smallest one.

* `laplacian_pair` (Theorem 1): minimum degree at least `δ ≥ 1`, and the `i`-th smallest Laplacian
  eigenvalue is less than `1`; then its sum with the `i`-th largest one is at least `δ + 1`.
* `laplacian_pair_all` (Theorem 2): the same for every `i`, if `δ ≥ 6`.
* `laplacian_ge_adjacency` (Theorem 4): if the `i`-th largest adjacency eigenvalue is larger than
  `Δ - 1`, where every degree is at most `Δ`, then the `i`-th largest Laplacian eigenvalue is larger
  by at least `1`.
* `laplacian_ge_mid` (Theorem 5): the `i`-th largest Laplacian eigenvalue is at least
  `δ (1 - 1 / t)`, where `t > 0` is the `i`-th largest adjacency eigenvalue.

Theorem 3 of the note (regular graphs of degree 3, 4, 5) is not in this file. The proof and the code
were written with Claude (Anthropic).
-/

namespace EigenvaluePairs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Eigenvalues of a real symmetric matrix and subspaces -/

section Spectral
variable {M : Matrix V V ℝ} (hM : M.IsHermitian)

/-- the `j`-th eigenvector, as a plain vector -/
def ev (j : V) : V → ℝ := (hM.eigenvectorBasis j).ofLp

/-- the coefficient of `x` at the `j`-th eigenvector -/
def co (j : V) (x : V → ℝ) : ℝ := ev hM j ⬝ᵥ x

lemma co_eq (j : V) (x : V → ℝ) :
    co hM j x = inner ℝ (hM.eigenvectorBasis j) (WithLp.toLp 2 x) := by
  simp only [co, ev, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm]

lemma sum_co_mul (x y : V → ℝ) : ∑ j, co hM j x * co hM j y = x ⬝ᵥ y := by
  have h := hM.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [dotProduct_comm x y, ← h]
  refine sum_congr rfl fun j _ => ?_
  simp only [co, ev]
  rw [dotProduct_comm y]

lemma co_mulVec (j : V) (x : V → ℝ) : co hM j (M *ᵥ x) = hM.eigenvalues j * co hM j x := by
  have h := hM.mulVec_eigenvectorBasis j
  have hs : Mᵀ = M := by
    ext i j
    simpa using hM.apply i j
  unfold co ev
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, h, smul_dotProduct, smul_eq_mul]

lemma quad_eq (x : V → ℝ) : x ⬝ᵥ M *ᵥ x = ∑ j, hM.eigenvalues j * co hM j x ^ 2 := by
  rw [← sum_co_mul hM]
  exact sum_congr rfl fun j _ => by rw [co_mulVec]; ring

lemma ev_linInd : LinearIndependent ℝ (ev hM) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h : co hM i (∑ j, g j • ev hM j) = g i := by
    simp only [co, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [sum_eq_single i]
    · have := hM.eigenvectorBasis.orthonormal.1 i
      have h2 : inner ℝ (hM.eigenvectorBasis i) (hM.eigenvectorBasis i) = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, this]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
      simp only [star_trivial] at h2
      simp only [ev]; rw [h2, mul_one]
    · intro j _ hj
      have h2 : inner ℝ (hM.eigenvectorBasis j) (hM.eigenvectorBasis i) = (0 : ℝ) :=
        hM.eigenvectorBasis.orthonormal.2 hj
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
      simp only [star_trivial] at h2
      simp only [ev]; rw [h2, mul_zero]
    · simp
  rw [hg] at h
  simpa [co] using h.symm

lemma co_ev_ne {i j : V} (h : i ≠ j) : co hM i (ev hM j) = 0 := by
  have h2 : inner ℝ (hM.eigenvectorBasis j) (hM.eigenvectorBasis i) = (0 : ℝ) :=
    hM.eigenvectorBasis.orthonormal.2 h.symm
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
  simpa only [star_trivial, co, ev] using h2

/-- the span of the eigenvectors with index in `J` -/
lemma exists_space (J : Finset V) (c : ℝ) (hc : ∀ j ∈ J, hM.eigenvalues j ≤ c) :
    ∃ U : Submodule ℝ (V → ℝ), Module.finrank ℝ U = #J ∧
      ∀ x ∈ U, x ⬝ᵥ M *ᵥ x ≤ c * (x ⬝ᵥ x) := by
  refine ⟨Submodule.span ℝ (Set.range fun j : J => ev hM j), ?_, ?_⟩
  · have li : LinearIndependent ℝ (fun j : J => ev hM j) :=
      (ev_linInd hM).comp _ Subtype.val_injective
    rw [finrank_span_eq_card li]; simp
  · intro x hx
    have h0 : ∀ i ∉ J, co hM i x = 0 := by
      intro i hi
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨j, rfl⟩ := h
        exact co_ev_ne hM (fun e => hi (e ▸ j.2))
      | zero => simp [co]
      | add x y _ _ hx hy => simp only [co, dotProduct_add] at *; rw [hx, hy, add_zero]
      | smul a x _ hx => simp only [co, dotProduct_smul] at *; rw [hx, smul_zero]
    rw [quad_eq hM, ← sum_co_mul hM, mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ J
    · nlinarith [hc j hj, sq_nonneg (co hM j x)]
    · rw [h0 j hj]; simp

/-- the vertex that carries the `i`-th largest eigenvalue -/
def idx : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)

lemma eig_idx (i : Fin (Fintype.card V)) : hM.eigenvalues (idx i) = hM.eigenvalues₀ i := by
  simp [IsHermitian.eigenvalues, idx]

/-- a space of dimension `n - i` on which the form is at most the `i`-th largest eigenvalue -/
lemma exists_low (i : Fin (Fintype.card V)) :
    ∃ U : Submodule ℝ (V → ℝ), Module.finrank ℝ U = Fintype.card V - i ∧
      ∀ x ∈ U, x ⬝ᵥ M *ᵥ x ≤ hM.eigenvalues₀ i * (x ⬝ᵥ x) := by
  obtain ⟨U, h1, h2⟩ := exists_space hM ((Finset.Ici i).map idx.toEmbedding)
    (hM.eigenvalues₀ i) (by
      intro j hj
      simp only [mem_map_equiv, mem_Ici] at hj
      have := hM.eigenvalues₀_antitone hj
      rwa [← eig_idx, Equiv.apply_symm_apply] at this)
  exact ⟨U, by rw [h1, card_map, Fin.card_Ici], h2⟩

/-- if the form is at least `c` on a space of dimension larger than `i`, then the `i`-th largest
eigenvalue (counted from `0`) is at least `c` -/
lemma le_eigenvalue (i : Fin (Fintype.card V)) (W : Submodule ℝ (V → ℝ)) (c : ℝ)
    (hW : (i : ℕ) < Module.finrank ℝ W) (h : ∀ x ∈ W, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ M *ᵥ x) :
    c ≤ hM.eigenvalues₀ i := by
  obtain ⟨U, h1, h2⟩ := exists_low hM i
  have hne : W ⊓ U ≠ ⊥ := by
    intro hbot
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq W U
    have h4 := Submodule.finrank_le (W ⊔ U)
    rw [hbot, finrank_bot] at h3
    rw [Module.finrank_fintype_fun_eq_card] at h4
    have := i.2
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hpos : 0 < x ⬝ᵥ x := by
    have : x ⬝ᵥ x ≠ 0 := by rwa [Ne, dotProduct_self_eq_zero]
    have h0 : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg _
    exact lt_of_le_of_ne h0 (Ne.symm this)
  have := (h x hx.1).trans (h2 x hx.2)
  exact le_of_mul_le_mul_right this hpos

/-- the span of the first eigenvectors: the form is at least the `i`-th largest eigenvalue -/
lemma exists_high (i : Fin (Fintype.card V)) :
    ∃ U : Submodule ℝ (V → ℝ), Module.finrank ℝ U = i + 1 ∧
      ∀ x ∈ U, hM.eigenvalues₀ i * (x ⬝ᵥ x) ≤ x ⬝ᵥ M *ᵥ x := by
  let J : Finset V := (Finset.Iic i).map idx.toEmbedding
  have hc : ∀ j ∈ J, hM.eigenvalues₀ i ≤ hM.eigenvalues j := by
    intro j hj
    simp only [J, mem_map_equiv, mem_Iic] at hj
    have := hM.eigenvalues₀_antitone hj
    rwa [← eig_idx hM (idx.symm j), Equiv.apply_symm_apply] at this
  refine ⟨Submodule.span ℝ (Set.range fun j : J => ev hM j), ?_, ?_⟩
  · have li : LinearIndependent ℝ (fun j : J => ev hM j) :=
      (ev_linInd hM).comp _ Subtype.val_injective
    rw [finrank_span_eq_card li, Fintype.card_coe, card_map, Fin.card_Iic]
  · intro x hx
    have h0 : ∀ i ∉ J, co hM i x = 0 := by
      intro i hi
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨j, rfl⟩ := h
        exact co_ev_ne hM (fun e => hi (e ▸ j.2))
      | zero => simp [co]
      | add x y _ _ hx hy => simp only [co, dotProduct_add] at *; rw [hx, hy, add_zero]
      | smul a x _ hx => simp only [co, dotProduct_smul] at *; rw [hx, smul_zero]
    rw [quad_eq hM, ← sum_co_mul hM, mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ J
    · nlinarith [hc j hj, sq_nonneg (co hM j x)]
    · rw [h0 j hj]; simp

/-- if the form is at most `c` on a space `W` with `dim W + i ≥ n`, then the `i`-th largest
eigenvalue (counted from `0`) is at most `c` -/
lemma eigenvalue_le (i : Fin (Fintype.card V)) (W : Submodule ℝ (V → ℝ)) (c : ℝ)
    (hW : Fintype.card V ≤ Module.finrank ℝ W + i) (h : ∀ x ∈ W, x ⬝ᵥ M *ᵥ x ≤ c * (x ⬝ᵥ x)) :
    hM.eigenvalues₀ i ≤ c := by
  obtain ⟨U, h1, h2⟩ := exists_high hM i
  have hne : W ⊓ U ≠ ⊥ := by
    intro hbot
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq W U
    have h4 := Submodule.finrank_le (W ⊔ U)
    rw [hbot, finrank_bot] at h3
    rw [Module.finrank_fintype_fun_eq_card] at h4
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hpos : 0 < x ⬝ᵥ x := by
    have : x ⬝ᵥ x ≠ 0 := by rwa [Ne, dotProduct_self_eq_zero]
    have h0 : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg _
    exact lt_of_le_of_ne h0 (Ne.symm this)
  have := (h2 x hx.2).trans (h x hx.1)
  exact le_of_mul_le_mul_right this hpos

lemma sum_eig (f : ℝ → ℝ) : ∑ j, f (hM.eigenvalues j) = ∑ i, f (hM.eigenvalues₀ i) := by
  rw [← idx.sum_comp]
  exact sum_congr rfl fun i _ => by rw [eig_idx]

lemma ev_norm (j : V) : ∑ v, ev hM j v ^ 2 = 1 := by
  have h2 : inner ℝ (hM.eigenvectorBasis j) (hM.eigenvectorBasis j) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.1 j]; norm_num
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
  simp only [star_trivial] at h2
  rw [← h2]
  exact sum_congr rfl fun v _ => by simp only [ev]; ring

/-- the sum of the squares of the eigenvalues is the sum of the squares of the entries -/
lemma sum_sq_eig : ∑ j, hM.eigenvalues j ^ 2 = ∑ v, ∑ u, M u v ^ 2 := by
  have h1 : ∀ v, ∑ u, M u v ^ 2 = ∑ j, hM.eigenvalues j ^ 2 * ev hM j v ^ 2 := by
    intro v
    have h2 := sum_co_mul hM (M *ᵥ Pi.single v 1) (M *ᵥ Pi.single v 1)
    simp only [co_mulVec] at h2
    have h3 : ∀ j, co hM j (Pi.single v 1) = ev hM j v := fun j => by simp [co]
    simp only [h3] at h2
    calc ∑ u, M u v ^ 2 = (M *ᵥ Pi.single v 1) ⬝ᵥ (M *ᵥ Pi.single v 1) := by
          simp [dotProduct, pow_two]
      _ = _ := by rw [← h2]; exact sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← mul_sum, ev_norm, mul_one]

end Spectral

/-! ### The construction -/

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- entries of the adjacency matrix -/
def a (u v : V) : ℝ := if G.Adj u v then 1 else 0

omit [Fintype V] [DecidableEq V] in
lemma a_nonneg (u v : V) : 0 ≤ a G u v := by unfold a; split_ifs <;> norm_num
omit [Fintype V] [DecidableEq V] in
lemma a_symm (u v : V) : a G u v = a G v u := by unfold a; simp only [G.adj_comm]
omit [DecidableEq V] in
lemma sum_a (v : V) : ∑ w, a G v w = G.degree v := by
  simp [a, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]

/-- the energy -/
def Q (x : V → ℝ) : ℝ := (∑ v, ∑ w, a G v w * (x v - x w) ^ 2) / 2
/-- the form of the adjacency matrix -/
def B (x y : V → ℝ) : ℝ := ∑ v, ∑ w, a G v w * (x v * y w)

lemma lap_eq (x : V → ℝ) : x ⬝ᵥ G.lapMatrix ℝ *ᵥ x = Q G x := by
  have h := G.lapMatrix_toLinearMap₂' ℝ x
  rw [toLinearMap₂'_apply'] at h
  rw [h, Q]
  simp only [a, ite_mul, one_mul, zero_mul]

omit [DecidableEq V] in
lemma Q_eq (x : V → ℝ) : Q G x = ∑ v, (G.degree v : ℝ) * x v ^ 2 - B G x x := by
  have h1 : ∑ v, ∑ w, a G v w * x v ^ 2 = ∑ v, (G.degree v : ℝ) * x v ^ 2 :=
    sum_congr rfl fun v _ => by rw [← sum_mul, sum_a]
  have h2 : ∑ v, ∑ w, a G v w * x w ^ 2 = ∑ v, (G.degree v : ℝ) * x v ^ 2 := by
    rw [sum_comm, ← h1]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [a_symm]
  have : ∑ v, ∑ w, a G v w * (x v - x w) ^ 2 = ∑ v, ∑ w, a G v w * x v ^ 2
      + ∑ v, ∑ w, a G v w * x w ^ 2 - 2 * B G x x := by
    simp only [B, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
  rw [Q, this, h1, h2]; ring

omit [DecidableEq V] in
lemma B_symm (x y : V → ℝ) : B G x y = B G y x := by
  unfold B; rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [a_symm]; ring

omit [DecidableEq V] in
lemma B_add (x y : V → ℝ) : B G (x + y) (x + y) = B G x x + 2 * B G x y + B G y y := by
  have : B G (x + y) (x + y) = B G x x + B G x y + B G y x + B G y y := by
    simp only [B, ← sum_add_distrib, Pi.add_apply]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
  rw [this, B_symm G y x]; ring

/-- there is an independent set that every other vertex sees -/
lemma exists_indep : ∃ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
    ∀ w ∉ S, ∃ s ∈ S, G.Adj w s := by
  classical
  let F : Finset (Finset V) := univ.filter fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v
  obtain ⟨S, hS, hmax⟩ := F.exists_max_image Finset.card ⟨∅, by simp [F]⟩
  simp only [F, mem_filter, mem_univ, true_and] at hS hmax
  refine ⟨S, hS, fun w hw => ?_⟩
  by_contra hcon
  push Not at hcon
  have := hmax (insert w S) (by
    intro u hu v hv
    rcases mem_insert.1 hu with hu' | hu' <;> rcases mem_insert.1 hv with hv' | hv'
    · rw [hu', hv']; exact G.loopless.irrefl _
    · rw [hu']; exact hcon v hv'
    · rw [hv']; exact fun h => hcon u hu' h.symm
    · exact hS u hu' v hv')
  rw [card_insert_of_notMem hw] at this
  omega

variable {G}
variable {S : Finset V} (hS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) (hD : ∀ w ∉ S, ∃ s ∈ S, G.Adj w s)

/-- the part of `x` on `S` -/
def pS (S : Finset V) (x : V → ℝ) (v : V) : ℝ := if v ∈ S then x v else 0
/-- the part of `x` outside of `S` -/
def pT (S : Finset V) (x : V → ℝ) (v : V) : ℝ := if v ∈ S then 0 else x v
variable (G) in
/-- the sums of `x` over the neighbours of the vertices of `S` -/
def rr (S : Finset V) (x : V → ℝ) (v : V) : ℝ := if v ∈ S then ∑ w, a G v w * pT S x w else 0

omit [Fintype V] in
lemma split (x : V → ℝ) : x = pS S x + pT S x := by
  funext v; simp only [pS, pT, Pi.add_apply]; split_ifs <;> simp

include hS in
lemma B_zero (x y : V → ℝ) (hx : ∀ v ∉ S, x v = 0) (hy : ∀ v ∉ S, y v = 0) : B G x y = 0 := by
  refine sum_eq_zero fun v _ => sum_eq_zero fun w _ => ?_
  by_cases hv : v ∈ S
  · by_cases hw : w ∈ S
    · simp [a, hS v hv w hw]
    · simp [hy w hw]
  · simp [hx v hv]

lemma B_cross (x y : V → ℝ) (hx : ∀ v ∉ S, x v = 0) :
    B G x (pT S y) = ∑ v, x v * rr G S y v := by
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ S
  · simp only [rr, hv, if_true, mul_sum]
    exact sum_congr rfl fun w _ => by ring
  · simp [hx v hv]

include hD in
/-- the energy of a vector that vanishes on `S` is at least its square norm -/
lemma Q_pT (x : V → ℝ) : ∑ v, pT S x v ^ 2 ≤ Q G (pT S x) := by
  set q := pT S x with hq
  have q0 : ∀ v ∈ S, q v = 0 := fun v hv => by simp [hq, pT, hv]
  have key : ∀ w, q w ^ 2 ≤ ∑ s ∈ S, a G w s * q w ^ 2 := by
    intro w
    by_cases hw : w ∈ S
    · simp [q0 w hw]
    · obtain ⟨s, hs, h⟩ := hD w hw
      calc q w ^ 2 = a G w s * q w ^ 2 := by simp [a, h]
        _ ≤ _ := single_le_sum (f := fun s => a G w s * q w ^ 2)
            (fun s _ => mul_nonneg (a_nonneg G w s) (sq_nonneg _)) hs
  have h1 : ∑ w, q w ^ 2 ≤ ∑ v ∈ S, ∑ w, a G v w * (q v - q w) ^ 2 := by
    calc ∑ w, q w ^ 2 ≤ ∑ w, ∑ s ∈ S, a G w s * q w ^ 2 := sum_le_sum fun w _ => key w
      _ = ∑ v ∈ S, ∑ w, a G v w * (q v - q w) ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun v hv => sum_congr rfl fun w _ => by
          rw [q0 v hv, a_symm]; ring
  have h2 : ∑ w, q w ^ 2 ≤ ∑ v ∈ Sᶜ, ∑ w, a G v w * (q v - q w) ^ 2 := by
    calc ∑ w, q w ^ 2 = ∑ w ∈ Sᶜ, q w ^ 2 := by
          symm; refine sum_subset (subset_univ _) fun w _ hw => ?_
          rw [q0 w (by simpa using hw)]; norm_num
      _ ≤ ∑ w ∈ Sᶜ, ∑ s ∈ S, a G w s * q w ^ 2 := sum_le_sum fun w _ => key w
      _ ≤ _ := by
        refine sum_le_sum fun w _ => ?_
        calc ∑ s ∈ S, a G w s * q w ^ 2 = ∑ s ∈ S, a G w s * (q w - q s) ^ 2 :=
              sum_congr rfl fun s hs => by rw [q0 s hs, sub_zero]
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
              fun s _ _ => mul_nonneg (a_nonneg G w s) (sq_nonneg _)
  have h3 := sum_add_sum_compl S (fun v => ∑ w, a G v w * (q v - q w) ^ 2)
  unfold Q
  linarith

variable (G) in
/-- the new vector: `r / (1 - ε)` on `S` and `-x` outside -/
def yy (S : Finset V) (ε : ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x := (1 - ε)⁻¹ • rr G S x + (-1 : ℝ) • pT S x
  map_add' x y := by
    funext v
    simp only [rr, pT, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rw [show (∑ w, a G v w * if w ∈ S then 0 else x w + y w)
        = (∑ w, a G v w * if w ∈ S then 0 else x w) + ∑ w, a G v w * if w ∈ S then 0 else y w from by
          rw [← sum_add_distrib]; exact sum_congr rfl fun w _ => by split_ifs <;> ring]
      ring
    · ring
  map_smul' c x := by
    funext v
    simp only [rr, pT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [show (∑ w, a G v w * if w ∈ S then 0 else c * x w)
        = c * ∑ w, a G v w * if w ∈ S then 0 else x w from by
          rw [mul_sum]; exact sum_congr rfl fun w _ => by split_ifs <;> ring]
      ring
    · ring

lemma yy_apply (ε : ℝ) (x : V → ℝ) :
    yy G S ε x = (1 - ε)⁻¹ • rr G S x + (-1 : ℝ) • pT S x := rfl

include hS hD in
/-- the main estimate -/
lemma main_ineq {δ ε : ℝ} (hδ : ∀ v, δ ≤ G.degree v) (hε : ε < 1) (h1 : 1 ≤ δ) (x : V → ℝ)
    (hx : Q G x ≤ ε * (x ⬝ᵥ x)) :
    (δ + 1 - ε) * (yy G S ε x ⬝ᵥ yy G S ε x) ≤ Q G (yy G S ε x) := by
  set β := (1 - ε)⁻¹ with hβ
  have e1 : 0 < 1 - ε := by linarith
  have e2 : 0 < δ - ε := by linarith
  have hβ1 : β * (1 - ε) = 1 := inv_mul_cancel₀ e1.ne'
  have β0 : 0 < β := inv_pos.2 e1
  set q := pT S x with hq
  set p := pS S x with hp
  set r := rr G S x with hr
  have p0 : ∀ v ∉ S, p v = 0 := fun v hv => by simp [hp, pS, hv]
  have r0 : ∀ v ∉ S, r v = 0 := fun v hv => by simp [hr, rr, hv]
  have q0 : ∀ v ∈ S, q v = 0 := fun v hv => by simp [hq, pT, hv]
  -- the three numbers
  set R := ∑ v, r v ^ 2 with hR
  set N := ∑ v, q v ^ 2 with hN
  set K := ∑ v, (G.degree v : ℝ) * q v ^ 2 - B G q q with hK
  have hKN : N ≤ K := by
    have := Q_pT (G := G) (S := S) hD x
    rwa [Q_eq] at this
  have norm_add : ∀ z : V → ℝ, (∀ v ∉ S, z v = 0) → ∀ (d : V → ℝ) (c : ℝ),
      ∑ v, d v * (z + c • q) v ^ 2 = ∑ v, d v * z v ^ 2 + c ^ 2 * ∑ v, d v * q v ^ 2 := by
    intro z hz d c
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S
    · simp [q0 v hv]
    · simp [hz v hv]; ring
  -- the energy of `x`
  have hxs : x = p + (1 : ℝ) • q := by rw [one_smul]; exact split x
  have Bs : ∀ z : V → ℝ, (∀ v ∉ S, z v = 0) → ∀ c : ℝ,
      B G (z + c • q) (z + c • q) = 2 * c * ∑ v, z v * r v + c ^ 2 * B G q q := by
    intro z hz c
    have h2 : B G z (c • q) = c * ∑ v, z v * r v := by
      rw [← B_cross (G := G) (S := S) z x hz, B, B, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun w _ => by simp only [Pi.smul_apply, smul_eq_mul, hq]; ring
    have h3 : B G (c • q) (c • q) = c ^ 2 * B G q q := by
      simp only [B, mul_sum, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
    rw [B_add, B_zero hS z z hz hz, h2, h3]; ring
  have dot : ∀ z : V → ℝ, z ⬝ᵥ z = ∑ v, 1 * z v ^ 2 := fun z =>
    sum_congr rfl fun v _ => by ring
  have ex : Q G x = ∑ v, (G.degree v : ℝ) * p v ^ 2 - 2 * ∑ v, p v * r v + K := by
    rw [hxs, Q_eq, norm_add p p0, Bs p p0, hK]; ring
  have nx : x ⬝ᵥ x = ∑ v, p v ^ 2 + N := by
    conv_lhs => rw [hxs]
    rw [dot, norm_add p p0]; simp [hN]
  -- completing the square on `S`
  have sq : ∀ v, -(r v ^ 2 / (δ - ε)) ≤
      (G.degree v : ℝ) * p v ^ 2 - 2 * (p v * r v) - ε * p v ^ 2 := by
    intro v
    have h2 : (δ - ε) * p v ^ 2 ≤ (G.degree v : ℝ) * p v ^ 2 - ε * p v ^ 2 := by
      nlinarith [hδ v, sq_nonneg (p v)]
    have h3 : 0 ≤ ((δ - ε) * p v - r v) ^ 2 / (δ - ε) := by positivity
    have h4 : ((δ - ε) * p v - r v) ^ 2 / (δ - ε)
        = (δ - ε) * p v ^ 2 - 2 * (p v * r v) + r v ^ 2 / (δ - ε) := by
      field_simp; ring
    linarith
  have hR1 : K - ε * N ≤ R / (δ - ε) := by
    have h2 := sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => sq v
    simp only [sum_neg_distrib, sum_sub_distrib, ← mul_sum, ← sum_div] at h2
    rw [ex, nx] at hx
    linarith
  have hR2 : (δ - ε) * (K - ε * N) ≤ R := by
    rwa [le_div_iff₀ e2, mul_comm] at hR1
  -- the energy of `y`
  have hy : yy G S ε x = β • r + (-1 : ℝ) • q := yy_apply ε x
  have βr0 : ∀ v ∉ S, (β • r) v = 0 := fun v hv => by simp [r0 v hv]
  have ey : Q G (yy G S ε x) = β ^ 2 * ∑ v, (G.degree v : ℝ) * r v ^ 2 + 2 * β * R + K := by
    have h2 : ∑ v, (β • r) v * r v = β * R := by
      rw [hR, mul_sum]
      exact sum_congr rfl fun v _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have h3 : ∑ v, (G.degree v : ℝ) * (β • r) v ^ 2 = β ^ 2 * ∑ v, (G.degree v : ℝ) * r v ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun v _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hy, Q_eq, norm_add _ βr0, Bs _ βr0, h2, h3, hK]; ring
  have ny : yy G S ε x ⬝ᵥ yy G S ε x = β ^ 2 * R + N := by
    have h2 : ∑ v, 1 * (β • r) v ^ 2 = β ^ 2 * R := by
      rw [hR, mul_sum]
      exact sum_congr rfl fun v _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hy, dot, norm_add _ βr0, h2]; simp [hN]
  have dR : δ * R ≤ ∑ v, (G.degree v : ℝ) * r v ^ 2 := by
    rw [hR, mul_sum]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hδ v) (sq_nonneg _)
  rw [ey, ny]
  have hb : β ^ 2 * (δ * R) ≤ β ^ 2 * ∑ v, (G.degree v : ℝ) * r v ^ 2 :=
    mul_le_mul_of_nonneg_left dR (sq_nonneg _)
  -- `β R ≥ (δ - ε) (K - ε N) β ≥ (δ - ε) N`
  have h5 : (δ - ε) * N ≤ β * R := by
    have h6 : (1 - ε) * N ≤ K - ε * N := by linarith
    have h7 : (δ - ε) * ((1 - ε) * N) ≤ R := (mul_le_mul_of_nonneg_left h6 e2.le).trans hR2
    calc (δ - ε) * N = β * (1 - ε) * ((δ - ε) * N) := by rw [hβ1, one_mul]
      _ = β * ((δ - ε) * ((1 - ε) * N)) := by ring
      _ ≤ β * R := mul_le_mul_of_nonneg_left h7 β0.le
  have h8 : β ^ 2 * (1 - ε) * R = β * R := by rw [pow_two, mul_assoc β β, hβ1, mul_one]
  nlinarith

include hS in
lemma yy_inj {δ ε : ℝ} (hδ : ∀ v, δ ≤ G.degree v) (hε : ε < 1) (h1 : 1 ≤ δ) (x : V → ℝ)
    (hx : Q G x ≤ ε * (x ⬝ᵥ x)) (h0 : yy G S ε x = 0) : x = 0 := by
  have hq : pT S x = 0 := by
    funext v
    have := congrFun h0 v
    rw [yy_apply] at this
    by_cases hv : v ∈ S
    · simp [pT, hv]
    · simpa [rr, hv] using this
  have hp : ∀ v ∉ S, x v = 0 := fun v hv => by simpa [pT, hv] using congrFun hq v
  rw [Q_eq, B_zero hS x x hp hp, sub_zero] at hx
  have h2 : δ * (x ⬝ᵥ x) ≤ ∑ v, (G.degree v : ℝ) * x v ^ 2 := by
    rw [dotProduct, mul_sum]
    exact sum_le_sum fun v _ => by nlinarith [hδ v, sq_nonneg (x v)]
  have h3 : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg _
  have h4 : x ⬝ᵥ x = 0 := by nlinarith
  exact dotProduct_self_eq_zero.1 h4

variable (G) in
/-- **Theorem 1.** Let `μ 0 ≥ μ 1 ≥ …` be the Laplacian eigenvalues of a graph in which every degree
is at least `δ ≥ 1`. If the `i`-th smallest one is less than `1`, then the sum of the `i`-th largest
and the `i`-th smallest one is at least `δ + 1`. -/
theorem laplacian_pair {δ : ℝ} (hδ : ∀ v, δ ≤ G.degree v) (h1 : 1 ≤ δ)
    (i : Fin (Fintype.card V)) (hi : (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i.rev < 1) :
    δ + 1 ≤ (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i
      + (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i.rev := by
  set hL := G.isHermitian_lapMatrix ℝ
  set ε := hL.eigenvalues₀ i.rev with hεdef
  obtain ⟨S, hS, hD⟩ := exists_indep G
  obtain ⟨U, hU, hUq⟩ := exists_low hL i.rev
  have hUq' : ∀ x ∈ U, Q G x ≤ ε * (x ⬝ᵥ x) := fun x hx => by
    rw [← lap_eq]; exact hUq x hx
  have inj : Function.Injective ((yy G S ε).domRestrict U) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (yy_inj hS hδ hi h1 x (hUq' x x.2) hx)
  have key := le_eigenvalue hL i (LinearMap.range ((yy G S ε).domRestrict U)) (δ + 1 - ε) (by
    rw [LinearMap.finrank_range_of_inj inj, hU, Fin.val_rev]
    have := i.2; omega) (by
    rintro _ ⟨x, rfl⟩
    rw [lap_eq]
    exact main_ineq hS hD hδ hi h1 x (hUq' x x.2))
  linarith

/-! ### Theorem 4: adjacency eigenvalues above `Δ - 1` -/

variable (G) in
/-- a maximal independent subset of a set `P` of vertices -/
lemma exists_indep_in (P : Finset V) : ∃ S ⊆ P, (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
    ∀ w ∈ P, w ∉ S → ∃ s ∈ S, G.Adj w s := by
  classical
  let F : Finset (Finset V) := P.powerset.filter fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v
  obtain ⟨S, hS, hmax⟩ := F.exists_max_image Finset.card ⟨∅, by simp [F]⟩
  simp only [F, mem_filter, mem_powerset] at hS hmax
  refine ⟨S, hS.1, hS.2, fun w hP hw => ?_⟩
  by_contra hcon
  push Not at hcon
  have := hmax (insert w S) ⟨insert_subset hP hS.1, by
    intro u hu v hv
    rcases mem_insert.1 hu with hu' | hu' <;> rcases mem_insert.1 hv with hv' | hv'
    · rw [hu', hv']; exact G.loopless.irrefl _
    · rw [hu']; exact hcon v hv'
    · rw [hv']; exact fun h => hcon u hu' h.symm
    · exact hS.2 u hu' v hv'⟩
  rw [card_insert_of_notMem hw] at this
  omega

/-- the energy of a vector that vanishes on `S`, with the number of neighbours in `S` -/
lemma Q_pT' (S : Finset V) (x : V → ℝ) :
    ∑ w, (∑ s ∈ S, a G w s) * pT S x w ^ 2 ≤ Q G (pT S x) := by
  set q := pT S x with hq
  have q0 : ∀ v ∈ S, q v = 0 := fun v hv => by simp [hq, pT, hv]
  have h1 : ∑ w, (∑ s ∈ S, a G w s) * q w ^ 2 = ∑ v ∈ S, ∑ w, a G v w * (q v - q w) ^ 2 := by
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v hv => sum_congr rfl fun w _ => by rw [q0 v hv, a_symm]; ring
  have h2 : ∑ w, (∑ s ∈ S, a G w s) * q w ^ 2 ≤ ∑ v ∈ Sᶜ, ∑ w, a G v w * (q v - q w) ^ 2 := by
    calc ∑ w, (∑ s ∈ S, a G w s) * q w ^ 2 = ∑ w ∈ Sᶜ, (∑ s ∈ S, a G w s) * q w ^ 2 := by
          symm; refine sum_subset (subset_univ _) fun w _ hw => ?_
          rw [q0 w (by simpa using hw)]; ring
      _ ≤ _ := by
        refine sum_le_sum fun w _ => ?_
        calc (∑ s ∈ S, a G w s) * q w ^ 2 = ∑ s ∈ S, a G w s * (q w - q s) ^ 2 := by
              rw [sum_mul]; exact sum_congr rfl fun s hs => by rw [q0 s hs, sub_zero]
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
              fun s _ _ => mul_nonneg (a_nonneg G w s) (sq_nonneg _)
  have h3 := sum_add_sum_compl S (fun v => ∑ w, a G v w * (q v - q w) ^ 2)
  unfold Q
  linarith

variable (G) in
/-- the new vector: `r / κ` on `S₁`, `0` on `S \ S₁` and `-x` outside of `S` -/
def yz (S S₁ : Finset V) (κ : ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x := κ⁻¹ • pS S₁ (rr G S x) + (-1 : ℝ) • pT S x
  map_add' x y := by
    funext v
    have : (∑ w, a G v w * if w ∈ S then 0 else x w + y w)
        = (∑ w, a G v w * if w ∈ S then 0 else x w) + ∑ w, a G v w * if w ∈ S then 0 else y w := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun w _ => by split_ifs <;> ring
    simp only [pS, rr, pT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]
    split_ifs <;> ring
  map_smul' c x := by
    funext v
    have : (∑ w, a G v w * if w ∈ S then 0 else c * x w)
        = c * ∑ w, a G v w * if w ∈ S then 0 else x w := by
      rw [mul_sum]; exact sum_congr rfl fun w _ => by split_ifs <;> ring
    simp only [pS, rr, pT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, this]
    split_ifs <;> ring

lemma yz_apply (S S₁ : Finset V) (κ : ℝ) (x : V → ℝ) :
    yz G S S₁ κ x = κ⁻¹ • pS S₁ (rr G S x) + (-1 : ℝ) • pT S x := rfl

omit [DecidableEq V] in
lemma dot_eq (z : V → ℝ) : z ⬝ᵥ z = ∑ v, 1 * z v ^ 2 := sum_congr rfl fun v _ => by ring

omit [Fintype V] [DecidableEq V] in
lemma a_sq (u v : V) : a G u v * a G u v = a G u v := by unfold a; split_ifs <;> norm_num

omit [DecidableEq V] in
lemma adj_quad (x : V → ℝ) : x ⬝ᵥ G.adjMatrix ℝ *ᵥ x = B G x x := by
  simp only [B, dotProduct, mulVec, mul_sum, SimpleGraph.adjMatrix_apply, a]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring

/-- the estimate for Theorem 4 -/
lemma main_ineq' {Δ : ℕ} {t : ℝ} (hΔ : ∀ v, G.degree v ≤ Δ) (ht : (Δ : ℝ) - 1 < t) (ht' : t ≤ Δ)
    (ht0 : 0 < t) (S₁ S₂ : Finset V)
    (h1 : ∀ s ∈ S₁, G.degree s = Δ) (h2 : ∀ s ∈ S₂, G.degree s + 1 = Δ)
    (hS : ∀ u ∈ S₁ ∪ S₂, ∀ v ∈ S₁ ∪ S₂, ¬ G.Adj u v)
    (hD1 : ∀ w, G.degree w = Δ → w ∉ S₁ → ∃ s ∈ S₁, G.Adj w s)
    (hD2 : ∀ w, G.degree w + 1 = Δ → (∀ s ∈ S₁, ¬ G.Adj w s) → w ∉ S₂ → ∃ s ∈ S₂, G.Adj w s)
    (hdisj : Disjoint S₁ S₂) (x : V → ℝ) (hx : t * (x ⬝ᵥ x) ≤ B G x x) :
    (t + 1) * (yz G (S₁ ∪ S₂) S₁ (t + 1 - Δ) x ⬝ᵥ yz G (S₁ ∪ S₂) S₁ (t + 1 - Δ) x)
      ≤ Q G (yz G (S₁ ∪ S₂) S₁ (t + 1 - Δ) x) := by
  set S := S₁ ∪ S₂ with hSdef
  set κ := t + 1 - (Δ : ℝ) with hκ
  have κ0 : 0 < κ := by linarith
  have κ1 : κ ≤ 1 := by linarith
  set β := κ⁻¹ with hβ
  have hβ1 : β * κ = 1 := inv_mul_cancel₀ κ0.ne'
  have β0 : 0 < β := inv_pos.2 κ0
  set q := pT S x with hq
  set p := pS S x with hp
  set r := rr G S x with hr
  set r₁ := pS S₁ r with hr1
  have p0 : ∀ v ∉ S, p v = 0 := fun v hv => by simp [hp, pS, hv]
  have r0 : ∀ v ∉ S, r v = 0 := fun v hv => by simp [hr, rr, hv]
  have q0 : ∀ v ∈ S, q v = 0 := fun v hv => by simp [hq, pT, hv]
  have r10 : ∀ v ∉ S, r₁ v = 0 := fun v hv => by
    have : v ∉ S₁ := fun h => hv (mem_union_left _ h)
    simp [hr1, pS, this]
  set N := ∑ v, q v ^ 2 with hN
  set K := Q G q with hK
  have hBq : B G q q = ∑ v, (G.degree v : ℝ) * q v ^ 2 - K := by rw [hK, Q_eq]; ring
  have norm_add : ∀ z : V → ℝ, (∀ v ∉ S, z v = 0) → ∀ (d : V → ℝ) (c : ℝ),
      ∑ v, d v * (z + c • q) v ^ 2 = ∑ v, d v * z v ^ 2 + c ^ 2 * ∑ v, d v * q v ^ 2 := by
    intro z hz d c
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S
    · simp [q0 v hv]
    · simp [hz v hv]; ring
  have Bs : ∀ z : V → ℝ, (∀ v ∉ S, z v = 0) → ∀ c : ℝ,
      B G (z + c • q) (z + c • q) = 2 * c * ∑ v, z v * r v + c ^ 2 * B G q q := by
    intro z hz c
    have h2 : B G z (c • q) = c * ∑ v, z v * r v := by
      rw [← B_cross (G := G) (S := S) z x hz, B, B, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun w _ => by simp only [Pi.smul_apply, smul_eq_mul, hq]; ring
    have h3 : B G (c • q) (c • q) = c ^ 2 * B G q q := by
      simp only [B, mul_sum, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
    rw [B_add, B_zero hS z z hz hz, h2, h3]; ring
  -- step 1
  have hxs : x = p + (1 : ℝ) • q := by rw [one_smul]; exact split x
  have nx : x ⬝ᵥ x = ∑ v, p v ^ 2 + N := by
    conv_lhs => rw [hxs]
    rw [dot_eq, norm_add p p0]; simp [hN]
  have bx : B G x x = 2 * ∑ v, p v * r v + B G q q := by
    conv_lhs => rw [hxs]
    rw [Bs p p0]; ring
  have sq : 2 * t * ∑ v, p v * r v ≤ t ^ 2 * ∑ v, p v ^ 2 + ∑ v, r v ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun v _ => by nlinarith [sq_nonneg (t * p v - r v)]
  have hR : t * (t * N - B G q q) ≤ ∑ v, r v ^ 2 := by
    rw [nx, bx] at hx
    nlinarith [mul_le_mul_of_nonneg_left hx ht0.le]
  -- step 2: the part of `r` on `S₂`
  set R₁ := ∑ v, r₁ v ^ 2 with hR1
  have hR12 : ∑ v, r v ^ 2 = R₁ + ∑ s ∈ S₂, r s ^ 2 := by
    have e1 : ∑ v, r v ^ 2 = ∑ v ∈ S, r v ^ 2 := by
      symm; exact sum_subset (subset_univ _) fun v _ hv => by rw [r0 v hv]; norm_num
    have e2 : R₁ = ∑ v ∈ S₁, r v ^ 2 := by
      rw [hR1]; symm
      calc ∑ v ∈ S₁, r v ^ 2 = ∑ v ∈ S₁, r₁ v ^ 2 :=
            sum_congr rfl fun v hv => by simp [hr1, pS, hv]
        _ = _ := sum_subset (subset_univ _) fun v _ hv => by simp [hr1, pS, hv]
    rw [e1, e2, hSdef, sum_union hdisj]
  have hR2 : ∑ s ∈ S₂, r s ^ 2 ≤ t * ∑ w, (∑ s ∈ S₂, a G w s) * q w ^ 2 := by
    have e1 : ∀ s ∈ S₂, r s ^ 2 ≤ t * ∑ w, a G w s * q w ^ 2 := by
      intro s hs
      have hsS : s ∈ S := mem_union_right _ hs
      have e2 : r s = ∑ w, a G s w * (a G s w * q w) := by
        simp only [hr, rr, hsS, if_true]
        exact sum_congr rfl fun w _ => by rw [← mul_assoc, a_sq]
      have e3 : ∑ w, a G s w ^ 2 = (G.degree s : ℝ) := by
        rw [← sum_a]; exact sum_congr rfl fun w _ => by rw [pow_two, a_sq]
      have e4 : ∑ w, (a G s w * q w) ^ 2 = ∑ w, a G w s * q w ^ 2 :=
        sum_congr rfl fun w _ => by rw [mul_pow, pow_two (a G s w), a_sq, a_symm]
      have e5 : (G.degree s : ℝ) ≤ t := by
        have : (G.degree s : ℝ) + 1 = Δ := by exact_mod_cast h2 s hs
        linarith
      calc r s ^ 2 ≤ (∑ w, a G s w ^ 2) * ∑ w, (a G s w * q w) ^ 2 := by
            rw [e2]; exact sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (G.degree s : ℝ) * ∑ w, a G w s * q w ^ 2 := by rw [e3, e4]
        _ ≤ _ := mul_le_mul_of_nonneg_right e5
            (sum_nonneg fun w _ => mul_nonneg (a_nonneg G w s) (sq_nonneg _))
    calc ∑ s ∈ S₂, r s ^ 2 ≤ ∑ s ∈ S₂, t * ∑ w, a G w s * q w ^ 2 := sum_le_sum e1
      _ = _ := by
        rw [← mul_sum, sum_comm]; congr 1
        exact sum_congr rfl fun w _ => by rw [sum_mul]
  have hK' : ∑ w, (∑ s ∈ S, a G w s) * q w ^ 2 ≤ K := Q_pT' S x
  -- step 3: the energy of `y`
  have hy : yz G S S₁ κ x = β • r₁ + (-1 : ℝ) • q := yz_apply S S₁ κ x
  have βr0 : ∀ v ∉ S, (β • r₁) v = 0 := fun v hv => by simp [r10 v hv]
  have dd : ∑ v, (G.degree v : ℝ) * (β • r₁) v ^ 2 = β ^ 2 * (Δ * R₁) := by
    rw [hR1, mul_sum, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S₁
    · rw [h1 v hv]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    · have : r₁ v = 0 := by simp [hr1, pS, hv]
      simp [this]
  have rr1 : ∑ v, (β • r₁) v * r v = β * R₁ := by
    rw [hR1, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S₁
    · have : r₁ v = r v := by simp [hr1, pS, hv]
      simp only [Pi.smul_apply, smul_eq_mul, this]; ring
    · have : r₁ v = 0 := by simp [hr1, pS, hv]
      simp [this]
  have ey : Q G (yz G S S₁ κ x) = β ^ 2 * (Δ * R₁) + 2 * β * R₁ + K := by
    rw [hy, Q_eq, norm_add _ βr0, Bs _ βr0, dd, rr1, hBq]; ring
  have ny : yz G S S₁ κ x ⬝ᵥ yz G S S₁ κ x = β ^ 2 * R₁ + N := by
    have h2 : ∑ v, 1 * (β • r₁) v ^ 2 = β ^ 2 * R₁ := by
      rw [hR1, mul_sum]
      exact sum_congr rfl fun v _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hy, dot_eq, norm_add _ βr0, h2]; simp [hN]
  have hb : β ^ 2 * κ * R₁ = β * R₁ := by rw [pow_two, mul_assoc β β, hβ1, mul_one]
  have goal_eq : Q G (yz G S S₁ κ x) - (t + 1) * (yz G S S₁ κ x ⬝ᵥ yz G S S₁ κ x)
      = β * R₁ + K - (t + 1) * N := by
    rw [ey, ny]
    have : β ^ 2 * (Δ * R₁) - (t + 1) * (β ^ 2 * R₁) = -(β ^ 2 * κ * R₁) := by rw [hκ]; ring
    linear_combination this - hb
  -- step 4: vertex by vertex
  set A2 := ∑ w, (∑ s ∈ S₂, a G w s) * q w ^ 2 with hA2
  set AS := ∑ w, (∑ s ∈ S, a G w s) * q w ^ 2 with hAS
  set DD := ∑ v, (G.degree v : ℝ) * q v ^ 2 with hDD
  have hR1' : t * (t * N - DD + AS - A2) ≤ R₁ := by
    have : t * (t * N - B G q q) ≤ R₁ + t * A2 := by linarith
    rw [hBq] at this
    nlinarith [mul_le_mul_of_nonneg_left hK' ht0.le]
  have vert : 0 ≤ β * t * (t * N - DD + AS - A2) + AS - (t + 1) * N := by
    have : β * t * (t * N - DD + AS - A2) + AS - (t + 1) * N
        = ∑ w, (β * t * (t - G.degree w + (∑ s ∈ S, a G w s) - ∑ s ∈ S₂, a G w s)
          + (∑ s ∈ S, a G w s) - (t + 1)) * q w ^ 2 := by
      rw [hN, hDD, hAS, hA2]
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun w _ => by ring
    rw [this]
    refine sum_nonneg fun w _ => ?_
    by_cases hw : w ∈ S
    · rw [q0 w hw]; simp
    refine mul_nonneg ?_ (sq_nonneg _)
    have hw1 : w ∉ S₁ := fun h => hw (mem_union_left _ h)
    have hw2 : w ∉ S₂ := fun h => hw (mem_union_right _ h)
    have eS : ∑ s ∈ S, a G w s = ∑ s ∈ S₁, a G w s + ∑ s ∈ S₂, a G w s := by
      rw [hSdef, sum_union hdisj]
    set c := ∑ s ∈ S₁, a G w s with hc
    set b := ∑ s ∈ S₂, a G w s with hbb
    have c0 : 0 ≤ c := sum_nonneg fun s _ => a_nonneg G w s
    have b0 : 0 ≤ b := sum_nonneg fun s _ => a_nonneg G w s
    have c1 : (∃ s ∈ S₁, G.Adj w s) → 1 ≤ c := fun ⟨s, hs, h⟩ => by
      have e : a G w s = 1 := by simp [a, h]
      rw [← e]
      exact single_le_sum (f := fun s => a G w s) (fun s _ => a_nonneg G w s) hs
    have b1 : (∃ s ∈ S₂, G.Adj w s) → 1 ≤ b := fun ⟨s, hs, h⟩ => by
      have e : a G w s = 1 := by simp [a, h]
      rw [← e]
      exact single_le_sum (f := fun s => a G w s) (fun s _ => a_nonneg G w s) hs
    have hβt : 1 ≤ β * t := by
      have hD1' : (1 : ℝ) ≤ Δ := by
        have : 0 < Δ := by
          rcases Nat.eq_zero_or_pos Δ with h | h
          · rw [h] at ht'; norm_num at ht'; linarith
          · exact h
        exact_mod_cast this
      have : κ ≤ t := by linarith
      calc 1 = β * κ := hβ1.symm
        _ ≤ β * t := mul_le_mul_of_nonneg_left this β0.le
    have dle : (G.degree w : ℝ) ≤ Δ := by exact_mod_cast hΔ w
    -- `β t κ = t`
    have hβtκ : β * t * κ = t := by rw [mul_right_comm, hβ1, one_mul]
    have rew : β * t * (t - G.degree w + (∑ s ∈ S, a G w s) - b) + (∑ s ∈ S, a G w s) - (t + 1)
        = β * t * ((Δ : ℝ) - G.degree w + c - 1) + (c + b - 1) := by
      rw [eS]
      have : t - G.degree w + (c + b) - b = κ + ((Δ : ℝ) - G.degree w + c - 1) := by rw [hκ]; ring
      rw [this, mul_add, hβtκ]; ring
    rw [rew]
    have hpos : 0 ≤ β * t := by linarith
    by_cases hA : ∃ s ∈ S₁, G.Adj w s
    · have := c1 hA
      have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ (Δ : ℝ) - G.degree w + c - 1)
      linarith
    · have hne : G.degree w ≠ Δ := fun h => hA (hD1 w h hw1)
      have hlt : G.degree w + 1 ≤ Δ := lt_of_le_of_ne (hΔ w) hne
      by_cases hB : ∃ s ∈ S₂, G.Adj w s
      · have := b1 hB
        have h3 : (G.degree w : ℝ) + 1 ≤ Δ := by exact_mod_cast hlt
        have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ (Δ : ℝ) - G.degree w + c - 1)
        linarith
      · have hne2 : G.degree w + 1 ≠ Δ := fun h =>
          hB (hD2 w h (fun s hs hadj => hA ⟨s, hs, hadj⟩) hw2)
        have hlt2 : G.degree w + 2 ≤ Δ := by omega
        have h3 : (G.degree w : ℝ) + 2 ≤ Δ := by exact_mod_cast hlt2
        have : β * t * 1 ≤ β * t * ((Δ : ℝ) - G.degree w + c - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos
        linarith
  have : β * (t * (t * N - DD + AS - A2)) ≤ β * R₁ := mul_le_mul_of_nonneg_left hR1' β0.le
  have e9 : β * (t * (t * N - DD + AS - A2)) = β * t * (t * N - DD + AS - A2) := by ring
  linarith

omit [DecidableEq V] in
lemma B_le (x : V → ℝ) {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) : B G x x ≤ Δ * (x ⬝ᵥ x) := by
  have h0 : 0 ≤ Q G x := by
    unfold Q
    exact div_nonneg (sum_nonneg fun v _ => sum_nonneg fun w _ =>
      mul_nonneg (a_nonneg G v w) (sq_nonneg _)) (by norm_num)
  have h2 : ∑ v, (G.degree v : ℝ) * x v ^ 2 ≤ Δ * (x ⬝ᵥ x) := by
    rw [dotProduct, mul_sum]
    refine sum_le_sum fun v _ => ?_
    have : (G.degree v : ℝ) ≤ Δ := by exact_mod_cast hΔ v
    nlinarith [sq_nonneg (x v)]
  rw [Q_eq] at h0
  linarith

variable (G) in
/-- **Theorem 4.** If the `i`-th largest adjacency eigenvalue of a graph with maximum degree at most
`Δ` is larger than `Δ - 1`, then the `i`-th largest Laplacian eigenvalue is larger by at least `1`. -/
theorem laplacian_ge_adjacency {Δ : ℕ} (h0 : 1 ≤ Δ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (i : Fin (Fintype.card V)) (hi : (Δ : ℝ) - 1 < (G.isHermitian_adjMatrix ℝ).eigenvalues₀ i) :
    (G.isHermitian_adjMatrix ℝ).eigenvalues₀ i + 1 ≤
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i := by
  set hA := G.isHermitian_adjMatrix ℝ
  set hL := G.isHermitian_lapMatrix ℝ
  set t := hA.eigenvalues₀ i with ht
  have h0' : (1 : ℝ) ≤ Δ := by exact_mod_cast h0
  have t0 : 0 < t := by linarith
  have tΔ : t ≤ Δ := by
    refine eigenvalue_le hA i ⊤ Δ (by rw [finrank_top, Module.finrank_fintype_fun_eq_card]; omega) ?_
    intro x _
    rw [adj_quad]; exact B_le x hΔ
  obtain ⟨S₁, s1P, s1, d1⟩ := exists_indep_in G (univ.filter fun v => G.degree v = Δ)
  obtain ⟨S₂, s2P, s2, d2⟩ := exists_indep_in G
    (univ.filter fun v => G.degree v + 1 = Δ ∧ ∀ s ∈ S₁, ¬ G.Adj v s)
  have m1 : ∀ s ∈ S₁, G.degree s = Δ := fun s hs => by simpa using s1P hs
  have m2 : ∀ s ∈ S₂, G.degree s + 1 = Δ ∧ ∀ u ∈ S₁, ¬ G.Adj s u := fun s hs => by
    simpa using s2P hs
  have hS : ∀ u ∈ S₁ ∪ S₂, ∀ v ∈ S₁ ∪ S₂, ¬ G.Adj u v := by
    intro u hu v hv
    rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
    · exact s1 u hu v hv
    · exact fun h => (m2 v hv).2 u hu h.symm
    · exact (m2 u hu).2 v hv
    · exact s2 u hu v hv
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    have := m1 s h1; have := (m2 s h2).1; omega
  obtain ⟨U, hU, hUq⟩ := exists_high hA i
  have hUq' : ∀ x ∈ U, t * (x ⬝ᵥ x) ≤ B G x x := fun x hx => by
    rw [← adj_quad]; exact hUq x hx
  have inj : Function.Injective ((yz G (S₁ ∪ S₂) S₁ (t + 1 - Δ)).domRestrict U) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine Subtype.ext ?_
    have hp : ∀ v ∉ S₁ ∪ S₂, (x : V → ℝ) v = 0 := by
      intro v hv
      have h1 := congrFun hx v
      have h2 : v ∉ S₁ := fun h => hv (mem_union_left _ h)
      rw [LinearMap.domRestrict_apply, yz_apply] at h1
      simpa [pS, pT, h2, hv] using h1
    have h1 := hUq' x x.2
    rw [B_zero hS _ _ hp hp] at h1
    have h3 : 0 ≤ (x : V → ℝ) ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg _
    have h4 : (x : V → ℝ) ⬝ᵥ x = 0 := by nlinarith
    exact dotProduct_self_eq_zero.1 h4
  refine le_eigenvalue hL i (LinearMap.range ((yz G (S₁ ∪ S₂) S₁ (t + 1 - Δ)).domRestrict U))
    (t + 1) (by rw [LinearMap.finrank_range_of_inj inj, hU]; omega) ?_
  rintro _ ⟨x, rfl⟩
  rw [lap_eq]
  exact main_ineq' hΔ hi tΔ t0 S₁ S₂ m1 (fun s hs => (m2 s hs).1) hS
    (fun w hw h => d1 w (by simpa using hw) h)
    (fun w hw h h' => d2 w (by simpa using ⟨hw, h⟩) h') hdisj x (hUq' x x.2)

/-! ### Theorem 2: minimum degree at least 6 -/

variable (G) in
/-- the bound of Caro and Wei for the independence number -/
lemma caro_wei : ∃ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
    ∑ v, 1 / ((G.degree v : ℝ) + 1) ≤ #S := by
  have main : ∀ m : ℕ, ∀ W : Finset V, #W ≤ m → ∃ S ⊆ W, (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
      ∑ v ∈ W, 1 / ((G.degree v : ℝ) + 1) ≤ #S := by
    intro m
    induction m with
    | zero =>
      intro W hW
      have : W = ∅ := card_eq_zero.1 (Nat.le_zero.1 hW)
      exact ⟨∅, empty_subset _, by simp, by simp [this]⟩
    | succ m ih =>
      intro W hW
      rcases W.eq_empty_or_nonempty with h | h
      · exact ⟨∅, empty_subset _, by simp, by simp [h]⟩
      obtain ⟨v, hv, hmin⟩ := W.exists_min_image (fun v => G.degree v) h
      set C := insert v (G.neighborFinset v) with hC
      have hvC : v ∈ C := mem_insert_self _ _
      have hlt : #(W \ C) < #W :=
        card_lt_card ⟨sdiff_subset, fun h' => (mem_sdiff.1 (h' hv)).2 hvC⟩
      obtain ⟨S, hSW, hS, hsum⟩ := ih (W \ C) (by omega)
      have hvS : v ∉ S := fun h' => (mem_sdiff.1 (hSW h')).2 hvC
      have hnv : ∀ u ∈ S, ¬ G.Adj v u := fun u hu h' =>
        (mem_sdiff.1 (hSW hu)).2 (mem_insert_of_mem (by simpa using h'))
      refine ⟨insert v S, insert_subset hv (hSW.trans sdiff_subset), ?_, ?_⟩
      · intro a ha b hb
        rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
        · rw [ha', hb']; exact G.loopless.irrefl _
        · rw [ha']; exact hnv b hb'
        · rw [hb']; exact fun h' => hnv a ha' h'.symm
        · exact hS a ha' b hb'
      · have h1 : ∑ u ∈ W ∩ C, 1 / ((G.degree u : ℝ) + 1) ≤ 1 := by
          have hd : (0 : ℝ) < (G.degree v : ℝ) + 1 := by positivity
          calc ∑ u ∈ W ∩ C, 1 / ((G.degree u : ℝ) + 1)
              ≤ ∑ _u ∈ W ∩ C, 1 / ((G.degree v : ℝ) + 1) := by
                refine sum_le_sum fun u hu => ?_
                have : (G.degree v : ℝ) ≤ G.degree u := by
                  exact_mod_cast hmin u (mem_inter.1 hu).1
                exact one_div_le_one_div_of_le hd (by linarith)
            _ = #(W ∩ C) * (1 / ((G.degree v : ℝ) + 1)) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ ((G.degree v : ℝ) + 1) * (1 / ((G.degree v : ℝ) + 1)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have h2 : #(W ∩ C) ≤ G.degree v + 1 :=
                  (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans (by
                    rw [G.card_neighborFinset_eq_degree]))
                exact_mod_cast h2
            _ = 1 := by field_simp
        have h3 := sum_sdiff (f := fun u => 1 / ((G.degree u : ℝ) + 1))
          (inter_subset_left : W ∩ C ⊆ W)
        rw [sdiff_inter_self_left] at h3
        rw [card_insert_of_notMem hvS, ← h3]
        push_cast; linarith
  obtain ⟨S, _, h1, h2⟩ := main _ univ le_rfl
  exact ⟨S, h1, h2⟩

/-- part 1 of the lemma on one vertex -/
lemma part_one {d p q r s t : ℝ} (hd : 6 ≤ d) (_hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hsum : p + q + r = 1) (hs : 3 / 5 ≤ s) (hst : s ≤ t) (hm : s + t = d - 1)
    (H : ∀ κ : ℝ, 0 < κ → t ^ 2 * ((1 + 2 * κ) * p - κ ^ 2 * q) + r * (s * (s + 2 * κ * t)) ≤ d) :
    p ≤ q := by
  by_contra hpq
  push Not at hpq
  have t0 : 0 < t := by linarith
  rcases le_total r (1 / 2) with h | h
  · have h1 := H 1 one_pos
    have h2 : t ^ 2 * (1 - r) ≤ t ^ 2 * ((1 + 2 * 1) * p - 1 ^ 2 * q) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h3 : s * (s + 2 * 1 * t) = (d - 1) ^ 2 - t ^ 2 := by rw [← hm]; ring
    rw [h3] at h1
    have h4 : (d - 1) ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    have h5 : 0 ≤ (1 - 2 * r) * (4 * t ^ 2 - (d - 1) ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    have h6 : 0 ≤ r * (d - 1) ^ 2 := by positivity
    have h7 : 4 * d < (d - 1) ^ 2 := by nlinarith
    nlinarith
  · have h1 := H (12 / 5) (by norm_num)
    have h2 : 0 ≤ t ^ 2 * ((1 + 2 * (12 / 5)) * p - (12 / 5) ^ 2 * q) :=
      mul_nonneg (sq_nonneg t) (by linarith)
    have h3 : 3 / 5 * (d - 8 / 5) ≤ t * s := by nlinarith
    have h4 : 1 / 2 * (s * (s + 2 * (12 / 5) * t)) ≤ r * (s * (s + 2 * (12 / 5) * t)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    nlinarith [sq_nonneg s]

/-- part 2 of the lemma on one vertex -/
lemma part_two {d p q r s t u : ℝ} (hd : 6 ≤ d) (_hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hsum : p + q + r = 1) (hs0 : 0 ≤ s) (hs : s ≤ 3 / 5) (hm : s + t = d - 1)
    (hu : u * (d + 1) = 1)
    (H : ∀ κ : ℝ, 0 < κ → t ^ 2 * ((1 + 2 * κ) * p - κ ^ 2 * q) + r * (s * (s + 2 * κ * t)) ≤ d) :
    2 * p ≤ q + u := by
  by_contra hpq
  push Not at hpq
  have t1 : d - 8 / 5 ≤ t := by linarith
  have t0 : 0 < t := by linarith
  have u0 : 0 < u := by
    by_contra h; push Not at h; nlinarith
  rcases le_total r (1 / 2) with h | h
  · have h1 := H 1 one_pos
    have h2 : 0 ≤ r * (s * (s + 2 * 1 * t)) := by positivity
    have h3 : (1 / 6 + 4 * u / 3) ≤ (1 + 2 * 1) * p - 1 ^ 2 * q := by linarith
    have h4 : (d - 8 / 5) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) t1 2
    have h5 : (d - 8 / 5) ^ 2 * (1 / 6 + 4 * u / 3) ≤ d :=
      calc _ ≤ t ^ 2 * (1 / 6 + 4 * u / 3) := mul_le_mul_of_nonneg_right h4 (by linarith)
        _ ≤ t ^ 2 * ((1 + 2 * 1) * p - 1 ^ 2 * q) := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
        _ ≤ d := by linarith
    have h6 := mul_le_mul_of_nonneg_right h5 (by linarith : (0 : ℝ) ≤ 6 * (d + 1))
    have h7 : (d - 8 / 5) ^ 2 * (1 / 6 + 4 * u / 3) * (6 * (d + 1)) = (d - 8 / 5) ^ 2 * (d + 9) := by
      linear_combination 8 * (d - 8 / 5) ^ 2 * hu
    rw [h7] at h6
    obtain ⟨y, rfl⟩ : ∃ y, d = 6 + y := ⟨d - 6, by ring⟩
    have y0 : 0 ≤ y := by linarith
    nlinarith [pow_nonneg y0 3, pow_nonneg y0 2]
  · have h1 := H 1.366 (by norm_num)
    have h2 : 1.865 * u ≤ (1 + 2 * 1.366) * p - 1.366 ^ 2 * q := by nlinarith
    have h3 : t ^ 2 * (1.865 * u) ≤ t ^ 2 * ((1 + 2 * 1.366) * p - 1.366 ^ 2 * q) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
    have h4 : 1 / 2 * (s * (s + 2 * 1.366 * t)) ≤ r * (s * (s + 2 * 1.366 * t)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    have h5 : t ^ 2 * (1.865 * u) + 1.366 * (t * s) ≤ d := by nlinarith [sq_nonneg s]
    have h6 := mul_le_mul_of_nonneg_right h5 (by linarith : (0 : ℝ) ≤ d + 1)
    have h7 : (t ^ 2 * (1.865 * u) + 1.366 * (t * s)) * (d + 1)
        = 1.865 * t ^ 2 + 1.366 * (d + 1) * (t * s) := by
      linear_combination 1.865 * t ^ 2 * hu
    rw [h7] at h6
    have ht : t = d - 1 - s := by linarith
    subst ht
    -- concave in `s`: compare with the chord
    have hc : 0 ≤ s * (3 / 5 - s) := mul_nonneg hs0 (by linarith)
    have hc' : 0 ≤ (1.366 * (d + 1) - 1.865) * (s * (3 / 5 - s)) :=
      mul_nonneg (by linarith) hc
    have e : 1.865 * (d - 1 - s) ^ 2 + 1.366 * (d + 1) * ((d - 1 - s) * s)
        = (1.366 * (d + 1) - 1.865) * (s * (3 / 5 - s))
          + (1 - s / (3 / 5)) * (1.865 * (d - 1) ^ 2)
          + s / (3 / 5) * (1.865 * (d - 8 / 5) ^ 2 + 1.366 * (d + 1) * ((d - 8 / 5) * (3 / 5))) := by
      ring
    have e1 : d * (d + 1) < 1.865 * (d - 1) ^ 2 := by nlinarith
    have e2 : d * (d + 1)
        < 1.865 * (d - 8 / 5) ^ 2 + 1.366 * (d + 1) * ((d - 8 / 5) * (3 / 5)) := by nlinarith
    have w0 : 0 ≤ s / (3 / 5) := by positivity
    have w1 : 0 ≤ 1 - s / (3 / 5) := by
      rw [sub_nonneg, div_le_one (by norm_num)]; exact hs
    have m1 := mul_le_mul_of_nonneg_left e1.le w1
    have m2 := mul_le_mul_of_nonneg_left e2.le w0
    rw [e] at h6
    generalize 1.865 * (d - 1) ^ 2 = A at *
    generalize 1.865 * (d - 8 / 5) ^ 2 + 1.366 * (d + 1) * ((d - 8 / 5) * (3 / 5)) = A' at *
    generalize s / (3 / 5) = w at *
    rcases w0.eq_or_lt with h0 | h0
    · rw [← h0] at h6; linarith
    · have := mul_lt_mul_of_pos_left e2 h0
      linarith

section Local
variable {M : Matrix V V ℝ} (hM : M.IsHermitian)

lemma co_single (j v : V) : co hM j (Pi.single v 1) = ev hM j v := by simp [co]

lemma sum_ev_sq (v : V) : ∑ j, ev hM j v ^ 2 = 1 := by
  have h := sum_co_mul hM (Pi.single v 1) (Pi.single v 1)
  simp only [co_single] at h
  rw [show (Pi.single v (1 : ℝ) : V → ℝ) ⬝ᵥ Pi.single v 1 = 1 by simp] at h
  rw [← h]; exact sum_congr rfl fun j _ => by ring

lemma sum_ev_mul (v : V) : ∑ j, hM.eigenvalues j * ev hM j v ^ 2 = M v v := by
  have h := quad_eq hM (Pi.single v 1)
  simp only [co_single] at h
  rw [← h]; simp

lemma sum_ev_mul_sq (v : V) : ∑ j, hM.eigenvalues j ^ 2 * ev hM j v ^ 2 = ∑ u, M u v ^ 2 := by
  have h2 := sum_co_mul hM (M *ᵥ Pi.single v 1) (M *ᵥ Pi.single v 1)
  simp only [co_mulVec, co_single] at h2
  calc _ = (M *ᵥ Pi.single v 1) ⬝ᵥ (M *ᵥ Pi.single v 1) := by
        rw [← h2]; exact sum_congr rfl fun j _ => by ring
    _ = _ := by simp [dotProduct, pow_two]

end Local

variable (G) in
lemma lap_diag (v : V) : G.lapMatrix ℝ v v = G.degree v := by
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]

variable (G) in
lemma lap_col (v : V) : ∑ u, G.lapMatrix ℝ u v ^ 2 = (G.degree v : ℝ) ^ 2 + G.degree v := by
  have h : ∀ u, G.lapMatrix ℝ u v ^ 2 = (if u = v then (G.degree v : ℝ) ^ 2 else 0) + a G v u := by
    intro u
    by_cases huv : u = v
    · subst huv; rw [lap_diag]; simp [a]
    · have e : G.lapMatrix ℝ u v = - a G v u := by
        rw [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
          diagonal_apply_ne _ huv, SimpleGraph.adjMatrix_apply, a, zero_sub]
        simp only [G.adj_comm u v]
      rw [e, if_neg huv, zero_add, neg_sq, pow_two, a_sq]
  simp only [h, sum_add_distrib, sum_a]
  simp

set_option maxHeartbeats 1600000 in
-- one long proof with many local definitions
variable (G) in
/-- **Theorem 2.** In a graph with minimum degree at least `δ ≥ 6` the sum of the `i`-th largest and
the `i`-th smallest Laplacian eigenvalue is at least `δ + 1`, for every `i`. -/
theorem laplacian_pair_all {δ : ℝ} (h6 : 6 ≤ δ) (hδ : ∀ v, δ ≤ G.degree v)
    (i : Fin (Fintype.card V)) :
    δ + 1 ≤ (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i
      + (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i.rev := by
  wlog hir : i ≤ i.rev generalizing i
  · have := this i.rev (by rw [Fin.rev_rev]; exact (le_total _ _).resolve_left hir)
    rw [Fin.rev_rev] at this; linarith
  set hL := G.isHermitian_lapMatrix ℝ with hLdef
  set ε := hL.eigenvalues₀ i.rev with hε
  rcases lt_or_ge ε 1 with h1 | h1
  · exact laplacian_pair G hδ (by linarith) i h1
  have hanti := hL.eigenvalues₀_antitone hir
  by_contra hcon
  push Not at hcon
  set x := δ + 1 - ε with hx
  have hxi : hL.eigenvalues₀ i < x := by linarith
  have hεx : ε < x := lt_of_le_of_lt hanti hxi
  set s := ε - 1 with hs
  -- the functions that count
  let lo : ℝ → ℝ := fun y => if y ≤ ε then 1 else 0
  let hi : ℝ → ℝ := fun y => if x ≤ y then 1 else 0
  let P : V → ℝ := fun v => ∑ j, lo (hL.eigenvalues j) * ev hL j v ^ 2
  let R : V → ℝ := fun v => ∑ j, hi (hL.eigenvalues j) * ev hL j v ^ 2
  have swap : ∀ f : ℝ → ℝ, ∑ v, ∑ j, f (hL.eigenvalues j) * ev hL j v ^ 2
      = ∑ k, f (hL.eigenvalues₀ k) := by
    intro f
    rw [sum_comm, ← sum_eig hL f]
    exact sum_congr rfl fun j _ => by rw [← mul_sum, ev_norm, mul_one]
  have hP : ∑ v, P v = ∑ k, lo (hL.eigenvalues₀ k) := swap lo
  have hR : ∑ v, R v = ∑ k, hi (hL.eigenvalues₀ k) := swap hi
  have lo0 : ∀ y, 0 ≤ lo y := fun y => by simp only [lo]; split_ifs <;> norm_num
  have hi0 : ∀ y, 0 ≤ hi y := fun y => by simp only [hi]; split_ifs <;> norm_num
  have cP : (i : ℝ) + 1 ≤ ∑ v, P v := by
    rw [hP]
    calc (i : ℝ) + 1 = ∑ k ∈ Ici i.rev, (1 : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one, Fin.card_Ici, Fin.val_rev]
          have : Fintype.card V - (Fintype.card V - ((i : ℕ) + 1)) = i + 1 := by
            have := i.2; omega
          rw [this]; push_cast; rfl
      _ ≤ ∑ k ∈ Ici i.rev, lo (hL.eigenvalues₀ k) := by
          refine sum_le_sum fun k hk => ?_
          have : hL.eigenvalues₀ k ≤ ε := hL.eigenvalues₀_antitone (mem_Ici.1 hk)
          simp [lo, this]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => lo0 _
  have cR : ∑ v, R v ≤ i := by
    rw [hR]
    calc ∑ k, hi (hL.eigenvalues₀ k) = ∑ k ∈ Iio i, hi (hL.eigenvalues₀ k) := by
          symm; refine sum_subset (subset_univ _) fun k _ hk => ?_
          have : hL.eigenvalues₀ k ≤ hL.eigenvalues₀ i :=
            hL.eigenvalues₀_antitone (not_lt.1 (by simpa using hk))
          have : ¬ x ≤ hL.eigenvalues₀ k := by linarith
          simp [hi, this]
      _ ≤ ∑ k ∈ Iio i, (1 : ℝ) := sum_le_sum fun k _ => by
          simp only [hi]; split_ifs <;> norm_num
      _ = i := by rw [sum_const, nsmul_eq_mul, mul_one, Fin.card_Iio]
  -- one vertex
  have vertex : ∀ v, 0 ≤ P v ∧ 0 ≤ R v ∧ 0 ≤ 1 - P v - R v ∧ ∀ κ : ℝ, 0 < κ →
      ((G.degree v : ℝ) - 1 - s) ^ 2 * ((1 + 2 * κ) * P v - κ ^ 2 * R v)
        + (1 - P v - R v) * (s * (s + 2 * κ * ((G.degree v : ℝ) - 1 - s))) ≤ G.degree v := by
    intro v
    set d : ℝ := (G.degree v : ℝ) with hd
    have hdδ : δ ≤ d := hδ v
    set t := d - 1 - s with ht
    have w1 := sum_ev_sq hL v
    have w2 := sum_ev_mul hL v
    have w3 := sum_ev_mul_sq hL v
    rw [lap_diag] at w2
    rw [lap_col] at w3
    have rest : 1 - P v - R v = ∑ j, (1 - lo (hL.eigenvalues j) - hi (hL.eigenvalues j))
        * ev hL j v ^ 2 := by
      simp only [sub_mul, one_mul, sum_sub_distrib, w1, P, R]
    refine ⟨sum_nonneg fun j _ => mul_nonneg (lo0 _) (sq_nonneg _),
      sum_nonneg fun j _ => mul_nonneg (hi0 _) (sq_nonneg _), ?_, ?_⟩
    · rw [rest]
      refine sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _)
      simp only [lo, hi]
      split_ifs with h2 h3 h3
      · linarith
      · norm_num
      · norm_num
      · norm_num
    · intro κ hκ
      have total : ∑ j, ((d - hL.eigenvalues j) ^ 2 + 2 * (κ * t) * (d - hL.eigenvalues j))
          * ev hL j v ^ 2 = d := by
        have : ∀ j, ((d - hL.eigenvalues j) ^ 2 + 2 * (κ * t) * (d - hL.eigenvalues j))
            * ev hL j v ^ 2 = (d ^ 2 + 2 * (κ * t) * d) * ev hL j v ^ 2
              - (2 * d + 2 * (κ * t)) * (hL.eigenvalues j * ev hL j v ^ 2)
              + hL.eigenvalues j ^ 2 * ev hL j v ^ 2 := fun j => by ring
        simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, w1, w2, w3]
        ring
      have s0 : 0 ≤ s := by linarith
      have t0 : 0 ≤ t := by linarith
      have ct : 0 ≤ κ * t := mul_nonneg hκ.le t0
      have lhs : t ^ 2 * ((1 + 2 * κ) * P v - κ ^ 2 * R v)
          + (1 - P v - R v) * (s * (s + 2 * κ * t))
          = ∑ j, (t ^ 2 * (1 + 2 * κ) * lo (hL.eigenvalues j)
              - (κ * t) ^ 2 * hi (hL.eigenvalues j)
              + (1 - lo (hL.eigenvalues j) - hi (hL.eigenvalues j)) * (s * (s + 2 * κ * t)))
                * ev hL j v ^ 2 := by
        rw [rest]
        simp only [P, R, mul_sub, mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [lhs]
      conv_rhs => rw [← total]
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      set e := hL.eigenvalues j
      simp only [lo, hi]
      by_cases h2 : e ≤ ε
      · have h3 : ¬ x ≤ e := by linarith
        rw [if_pos h2, if_neg h3]
        have h4 : t ≤ d - e := by linarith
        have h5 : t ^ 2 ≤ (d - e) ^ 2 := pow_le_pow_left₀ t0 h4 2
        have h6 := mul_le_mul_of_nonneg_left h4 ct
        nlinarith
      · rw [if_neg h2]
        by_cases h3 : x ≤ e
        · rw [if_pos h3]
          nlinarith [sq_nonneg (d - e + κ * t)]
        · rw [if_neg h3]
          push Not at h3
          have h4 : s ≤ d - e := by linarith
          have h5 : s ^ 2 ≤ (d - e) ^ 2 := pow_le_pow_left₀ s0 h4 2
          have h6 := mul_le_mul_of_nonneg_left h4 ct
          nlinarith
  rcases le_total (3 / 5) s with h35 | h35
  · have : ∑ v, P v ≤ ∑ v, R v := by
      refine sum_le_sum fun v _ => ?_
      obtain ⟨v1, v2, v3, v4⟩ := vertex v
      have := hδ v
      exact part_one (d := (G.degree v : ℝ)) (r := 1 - P v - R v) (s := s)
        (t := (G.degree v : ℝ) - 1 - s) (by linarith) v1 v2 v3 (by ring) h35 (by linarith)
        (by ring) v4
    linarith
  · obtain ⟨S, hS, hcw⟩ := caro_wei G
    have h2 : ∑ v, 2 * P v ≤ ∑ v, (R v + 1 / ((G.degree v : ℝ) + 1)) := by
      refine sum_le_sum fun v _ => ?_
      obtain ⟨v1, v2, v3, v4⟩ := vertex v
      have := hδ v
      exact part_two (d := (G.degree v : ℝ)) (r := 1 - P v - R v) (s := s)
        (t := (G.degree v : ℝ) - 1 - s) (by linarith) v1 v2 v3 (by ring) (by linarith) h35
        (by ring) (by
          have : (G.degree v : ℝ) + 1 ≠ 0 := by positivity
          field_simp) v4
    rw [← mul_sum, sum_add_distrib] at h2
    -- the independent set gives large eigenvalues
    have hSi : #S ≤ (i : ℕ) := by
      by_contra hSi
      push Not at hSi
      have li : LinearIndependent ℝ (fun s : S => (Pi.single (s : V) (1 : ℝ) : V → ℝ)) :=
        (Pi.linearIndependent_single_one V ℝ).comp _ Subtype.val_injective
      have : δ ≤ hL.eigenvalues₀ i := by
        refine le_eigenvalue hL i
          (Submodule.span ℝ (Set.range fun s : S => (Pi.single (s : V) (1 : ℝ) : V → ℝ))) δ ?_ ?_
        · rw [finrank_span_eq_card li, Fintype.card_coe]; exact hSi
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
          rw [lap_eq, Q_eq, B_zero hS z z hz0 hz0, sub_zero, dotProduct, mul_sum]
          exact sum_le_sum fun v _ => by nlinarith [hδ v, sq_nonneg (z v)]
      linarith
    have : (#S : ℝ) ≤ i := by exact_mod_cast hSi
    linarith

/-! ### Theorem 5 -/

omit [DecidableEq V] in
/-- Cantelli's inequality for weights `w` with sum `1`, mean `0` and mean square `d` -/
lemma cantelli {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (w z : V → ℝ) (hw : ∀ j, 0 ≤ w j)
    (h0 : ∑ j, w j = 1) (h1 : ∑ j, z j * w j = 0) (h2 : ∑ j, z j ^ 2 * w j = d) :
    ∑ j, (if t ≤ z j then 1 else 0) * w j ≤ d / (d + t ^ 2) := by
  have hD : 0 < d + t ^ 2 := by positivity
  have e : ∑ j, (z j * t + d) ^ 2 / (d + t ^ 2) ^ 2 * w j = d / (d + t ^ 2) := by
    have : ∀ j, (z j * t + d) ^ 2 / (d + t ^ 2) ^ 2 * w j
        = (t ^ 2 * (z j ^ 2 * w j) + 2 * t * d * (z j * w j) + d ^ 2 * w j) / (d + t ^ 2) ^ 2 :=
      fun j => by ring
    simp only [this, ← sum_div, sum_add_distrib, ← mul_sum, h0, h1, h2]
    field_simp; ring
  rw [← e]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hw j)
  split_ifs with h
  · rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ hD.le (by nlinarith) 2
  · positivity

variable (G) in
/-- **Theorem 5.** If every degree is at least `δ`, and the `i`-th largest adjacency eigenvalue `t` is
positive, then the `i`-th largest Laplacian eigenvalue is at least `δ (1 - 1 / t)`. -/
theorem laplacian_ge_mid {δ : ℝ} (h1 : 0 < δ) (hδ : ∀ v, δ ≤ G.degree v)
    (i : Fin (Fintype.card V)) (hi : 0 < (G.isHermitian_adjMatrix ℝ).eigenvalues₀ i) :
    δ * (1 - 1 / (G.isHermitian_adjMatrix ℝ).eigenvalues₀ i) ≤
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i := by
  set hA := G.isHermitian_adjMatrix ℝ with hAd
  set hL := G.isHermitian_lapMatrix ℝ with hLd
  set t := hA.eigenvalues₀ i with ht
  by_contra hcon
  push Not at hcon
  set y := δ * (1 - 1 / t) with hy
  rcases le_or_gt y 0 with hy0 | hy0
  · -- the Laplacian is positive semidefinite
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 0 := ⟨0, rfl⟩
    have : 0 ≤ hL.eigenvalues₀ i := by
      refine le_eigenvalue hL i ⊤ 0
        (by rw [finrank_top, Module.finrank_fintype_fun_eq_card]; exact i.2) fun x _ => ?_
      rw [lap_eq, zero_mul, Q]
      exact div_nonneg (sum_nonneg fun v _ => sum_nonneg fun w _ =>
        mul_nonneg (a_nonneg G v w) (sq_nonneg _)) (by norm_num)
    linarith
  have t1 : 1 < t := by
    have : 0 < 1 - 1 / t := by
      by_contra h; push Not at h; nlinarith
    rw [sub_pos, div_lt_one hi] at this; exact this
  let f : ℝ → ℝ := fun e => if t ≤ e then 1 else 0
  let g : ℝ → ℝ := fun e => if e < y then 1 else 0
  have cf : (i : ℝ) + 1 ≤ ∑ v, ∑ j, f (hA.eigenvalues j) * ev hA j v ^ 2 := by
    rw [sum_comm]
    simp only [← mul_sum, ev_norm, mul_one]
    rw [sum_eig hA f]
    calc (i : ℝ) + 1 = ∑ k ∈ Iic i, (1 : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one, Fin.card_Iic]; push_cast; rfl
      _ ≤ ∑ k ∈ Iic i, f (hA.eigenvalues₀ k) := by
          refine sum_le_sum fun k hk => ?_
          have : t ≤ hA.eigenvalues₀ k := hA.eigenvalues₀_antitone (mem_Iic.1 hk)
          simp [f, this]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => by
          simp only [f]; split_ifs <;> norm_num
  have cg : (Fintype.card V : ℝ) - i ≤ ∑ v, ∑ j, g (hL.eigenvalues j) * ev hL j v ^ 2 := by
    rw [sum_comm]
    simp only [← mul_sum, ev_norm, mul_one]
    rw [sum_eig hL g]
    calc (Fintype.card V : ℝ) - i = ∑ k ∈ Ici i, (1 : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one, Fin.card_Ici, Nat.cast_sub i.2.le]
      _ ≤ ∑ k ∈ Ici i, g (hL.eigenvalues₀ k) := by
          refine sum_le_sum fun k hk => ?_
          have : hL.eigenvalues₀ k ≤ hL.eigenvalues₀ i := hL.eigenvalues₀_antitone (mem_Ici.1 hk)
          have : hL.eigenvalues₀ k < y := by linarith
          simp [g, this]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => by
          simp only [g]; split_ifs <;> norm_num
  have vertex : ∀ v, ∑ j, f (hA.eigenvalues j) * ev hA j v ^ 2
      + ∑ j, g (hL.eigenvalues j) * ev hL j v ^ 2 ≤ 1 := by
    intro v
    set d : ℝ := (G.degree v : ℝ) with hd
    have hdδ : δ ≤ d := hδ v
    have d0 : 0 < d := by linarith
    have e1 := cantelli d0 hi (fun j => ev hA j v ^ 2) hA.eigenvalues (fun j => sq_nonneg _)
      (sum_ev_sq hA v) (by rw [sum_ev_mul hA v]; simp) (by
        rw [sum_ev_mul_sq hA v]
        have : ∀ u, G.adjMatrix ℝ u v ^ 2 = a G v u := by
          intro u
          rw [SimpleGraph.adjMatrix_apply, a]
          simp only [G.adj_comm u v]
          split_ifs <;> norm_num
        simp only [this, sum_a, hd])
    have w1 := sum_ev_sq hL v
    have w2 := sum_ev_mul hL v
    have w3 := sum_ev_mul_sq hL v
    rw [lap_diag] at w2
    rw [lap_col] at w3
    have e2 := cantelli d0 (div_pos d0 hi) (fun j => ev hL j v ^ 2)
      (fun j => d - hL.eigenvalues j) (fun j => sq_nonneg _) w1 (by
        simp only [sub_mul, sum_sub_distrib, ← mul_sum, w1, w2]; ring) (by
        have : ∀ j, (d - hL.eigenvalues j) ^ 2 * ev hL j v ^ 2 = d ^ 2 * ev hL j v ^ 2
            - 2 * d * (hL.eigenvalues j * ev hL j v ^ 2)
            + hL.eigenvalues j ^ 2 * ev hL j v ^ 2 := fun j => by ring
        simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, w1, w2, w3]; ring)
    have e3 : ∑ j, g (hL.eigenvalues j) * ev hL j v ^ 2
        ≤ ∑ j, (if d / t ≤ d - hL.eigenvalues j then 1 else 0) * ev hL j v ^ 2 := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      by_cases h : hL.eigenvalues j < y
      · have h3 : y ≤ d - d / t := by
          have : d - d / t = d * (1 - 1 / t) := by ring
          rw [this, hy]
          refine mul_le_mul_of_nonneg_right hdδ ?_
          rw [sub_nonneg, div_le_one hi]; exact t1.le
        have h4 : d / t ≤ d - hL.eigenvalues j := by linarith
        rw [if_pos h4]; simp [g, h]
      · simp only [g, if_neg h]; split_ifs <;> norm_num
    have e4 : d / (d + t ^ 2) + d / (d + (d / t) ^ 2) = 1 := by
      have : 0 < d + t ^ 2 := by positivity
      field_simp
      ring
    have e1' : ∑ j, f (hA.eigenvalues j) * ev hA j v ^ 2 ≤ d / (d + t ^ 2) := e1
    linarith
  have total : ∑ v, (∑ j, f (hA.eigenvalues j) * ev hA j v ^ 2
      + ∑ j, g (hL.eigenvalues j) * ev hL j v ^ 2) ≤ Fintype.card V := by
    calc _ ≤ ∑ _v : V, (1 : ℝ) := sum_le_sum fun v _ => vertex v
      _ = _ := by simp
  rw [sum_add_distrib] at total
  linarith

end EigenvaluePairs

#print axioms EigenvaluePairs.laplacian_pair
#print axioms EigenvaluePairs.laplacian_pair_all
#print axioms EigenvaluePairs.laplacian_ge_adjacency
#print axioms EigenvaluePairs.laplacian_ge_mid
