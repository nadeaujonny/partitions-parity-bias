import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import ResistanceBound

/-!
# The largest Kirchhoff index for given edge-connectivity

A network on a finite set `V` is given by symmetric non-negative conductances `c x y`. We assume that
every cut has weight at least `lam > 0`; for a multigraph (`c x y` = number of edges) this means that it
is `lam`-edge-connected. We prove that the sum of the effective resistances over all pairs of vertices
is at most `(n ^ 3 - n) / (6 * lam)`, `n = |V|` (note `kirchhoff-edge-connectivity.pdf`, Section 3).

* `sum_abs_le`: the current through a vertex `w` for a unit current from `u` to `v` is at most
  `thr u v w`, a function of the three resistances.
* `resistance_le`: `lam * R u v ≤ 1 + ∑ w, thr u v w`.
* `kirchhoffIndex_le`: the bound for the Kirchhoff index.
-/

open Finset

namespace KirchhoffIndex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weighted Laplacian. -/
def lap (c : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ := ∑ y, c x y * (f x - f y)

/-- Symmetric non-negative conductances for which every cut has weight at least `lam > 0`. -/
structure Network (c : V → V → ℝ) (lam : ℝ) : Prop where
  symm : ∀ x y, c x y = c y x
  nonneg : ∀ x y, 0 ≤ c x y
  pos : 0 < lam
  cut : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → lam ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, c x y

/-- `f` is a potential for a unit current from `x` to `y`. -/
def IsUnitPotential (c : V → V → ℝ) (x y : V) (f : V → ℝ) : Prop :=
  ∀ z, lap c f z = (if z = x then 1 else 0) - (if z = y then 1 else 0)

variable {c : V → V → ℝ} {lam : ℝ}

omit [DecidableEq V] in
lemma lap_lin (a b : ℝ) (f g : V → ℝ) (x : V) :
    lap c (fun z => a * f z + b * g z) x = a * lap c f x + b * lap c g x := by
  unfold lap; rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

omit [DecidableEq V] in
lemma lap_sub_const (f : V → ℝ) (a : ℝ) (x : V) : lap c (fun z => f z - a) x = lap c f x := by
  unfold lap; exact sum_congr rfl fun y _ => by ring

omit [DecidableEq V] in
lemma pairing (hc : ∀ x y, c x y = c y x) (f g : V → ℝ) :
    ∑ x, g x * lap c f x = ∑ x, f x * lap c g x := by
  have h : ∀ f g : V → ℝ, ∑ x, g x * lap c f x
      = ∑ x, ∑ y, c x y * (g x * f x) - ∑ x, ∑ y, c x y * (g x * f y) := fun f g => by
    unfold lap; rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [h f g, h g f]
  congr 1
  · exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hc y x]; ring

/-- Minimum principle. -/
lemma min_principle (hN : Network c lam) {g : V → ℝ} (Z : Finset V) {z₀ : V} (hz₀ : z₀ ∈ Z)
    (hZ : ∀ z ∈ Z, 0 ≤ g z) (hg : ∀ y, y ∉ Z → 0 ≤ lap c g y) (x : V) : 0 ≤ g x := by
  classical
  obtain ⟨m, -, hm⟩ := exists_min_image univ g ⟨x, mem_univ x⟩
  refine le_trans ?_ (hm x (mem_univ x))
  by_contra hneg
  push Not at hneg
  let S : Finset V := univ.filter fun y => g y = g m
  have hS : S.Nonempty := ⟨m, by simp [S]⟩
  have hS' : Sᶜ.Nonempty := ⟨z₀, by
    simp only [S, mem_compl, mem_filter, mem_univ, true_and]
    intro h; have := hZ z₀ hz₀; linarith⟩
  have hcut := hN.pos.trans_le (hN.cut S hS hS')
  obtain ⟨a, haS, ha⟩ := exists_lt_of_sum_lt (s := S) (f := fun _ => (0 : ℝ))
    (g := fun x => ∑ y ∈ Sᶜ, c x y) (by simpa using hcut)
  obtain ⟨b, hbS, hb⟩ := exists_lt_of_sum_lt (s := Sᶜ) (f := fun _ => (0 : ℝ))
    (g := fun y => c a y) (by simpa using ha)
  have hga : g a = g m := (mem_filter.1 haS).2
  have hgb : g m < g b := lt_of_le_of_ne (hm b (mem_univ b)) fun h => by
    exact (mem_compl.1 hbS) (mem_filter.2 ⟨mem_univ _, h.symm⟩)
  have haZ : a ∉ Z := fun h => by have := hZ a h; linarith
  have h1 := hg a haZ
  have h2 : lap c g a < 0 := by
    unfold lap
    refine sum_neg' (fun y _ => ?_) ⟨b, mem_univ b, ?_⟩
    · exact mul_nonpos_of_nonneg_of_nonpos (hN.nonneg a y) (by
        have := hm y (mem_univ y); linarith)
    · exact mul_neg_of_pos_of_neg hb (by linarith)
  linarith

/-- Harmonic functions are constant. -/
lemma const_of_lap (hN : Network c lam) {g : V → ℝ} (hg : ∀ y, lap c g y = 0) (x z : V) :
    g x = g z := by
  have h1 := min_principle hN (g := fun y => g y - g z) {z} (mem_singleton_self z)
    (fun y hy => by rw [mem_singleton.1 hy]; simp) (fun y _ => by rw [lap_sub_const, hg]) x
  have h2 := min_principle hN (g := fun y => (-1) * g y + g z * 1) {z} (mem_singleton_self z)
    (fun y hy => by rw [mem_singleton.1 hy]; linarith) (fun y _ => by
      have := lap_lin (c := c) (-1) (g z) g (fun _ => 1) y
      rw [this, hg]; simp [lap]) x
  linarith

/-- Unit potentials exist. -/
lemma exists_potential (hN : Network c lam) (x y : V) :
    ∃ f, IsUnitPotential c x y f ∧ f y = 0 := by
  classical
  let L : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun f => lap c f
      map_add' := fun f g => by
        funext z; have := lap_lin (c := c) 1 1 f g z; simp only [one_mul] at this; exact this
      map_smul' := fun a f => by
        funext z; have := lap_lin (c := c) a 0 f f z; simp only [zero_mul, add_zero] at this; exact this }
  let s : (V → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have hs : ∀ g, s g = ∑ i, g i := fun g => by simp [s]
  have hle : LinearMap.range L ≤ LinearMap.ker s := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker, hs]
    have h1 := pairing hN.symm g (fun _ => 1)
    simp only [one_mul] at h1
    change ∑ i, lap c g i = 0
    rw [h1]; exact sum_eq_zero fun i _ => by simp [lap]
  have hone : (fun _ => (1 : ℝ) : V → ℝ) ≠ 0 := fun h => by
    have := congrFun h x; simp at this
  have hker : Module.finrank ℝ (LinearMap.ker L) = 1 := by
    have : LinearMap.ker L = Submodule.span ℝ {(fun _ => (1 : ℝ) : V → ℝ)} := by
      ext g
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro h
        exact ⟨g x, by
          funext z
          simpa using (const_of_lap hN (fun y => congrFun h y) x z)⟩
      · rintro ⟨a, rfl⟩
        funext z; change lap c _ z = 0; simp [lap]
    rw [this, finrank_span_singleton hone]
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
  refine ⟨fun z => f z - f y, fun z => ?_, sub_self _⟩
  rw [lap_sub_const]
  have := congrFun hf z
  change lap c f z = _ at this
  rw [this]; simp [Pi.single_apply]

lemma potential_unique (hN : Network c lam) {x y : V} {f g : V → ℝ} (hf : IsUnitPotential c x y f)
    (hg : IsUnitPotential c x y g) (a b : V) : f a - f b = g a - g b := by
  have := const_of_lap hN (g := fun z => 1 * f z + (-1) * g z) (fun y => by
    rw [lap_lin, hf, hg]; ring) a b
  linarith

open Classical in
/-- Effective resistance. -/
noncomputable def R (c : V → V → ℝ) (x y : V) : ℝ :=
  if h : ∃ f, IsUnitPotential c x y f then h.choose x - h.choose y else 0

lemma R_eq (hN : Network c lam) {x y : V} {f : V → ℝ} (hf : IsUnitPotential c x y f) :
    R c x y = f x - f y := by
  have h : ∃ f, IsUnitPotential c x y f := ⟨f, hf⟩
  rw [R, dif_pos h]; exact potential_unique hN h.choose_spec hf x y

lemma R_symm (hN : Network c lam) (x y : V) : R c x y = R c y x := by
  obtain ⟨f, hf, -⟩ := exists_potential hN x y
  have hg : IsUnitPotential c y x fun z => (-1) * f z + 0 * f z := fun z => by
    rw [lap_lin, hf]; ring
  rw [R_eq hN hf, R_eq hN hg]; ring

lemma R_self (hN : Network c lam) (x : V) : R c x x = 0 := by
  obtain ⟨f, hf, -⟩ := exists_potential hN x x
  rw [R_eq hN hf, sub_self]

/-- Resistance at `u` in the star that is equivalent to the network with the terminals `u, v, w`. -/
noncomputable def leg (c : V → V → ℝ) (u v w : V) : ℝ := (R c u v + R c u w - R c v w) / 2

/-- Upper bound for the current through `w` for a unit current from `u` to `v`. -/
noncomputable def thr (c : V → V → ℝ) (u v w : V) : ℝ :=
  leg c u v w * leg c v u w /
    (leg c u v w * leg c v u w + leg c v u w * leg c w u v + leg c w u v * leg c u v w)

/-- The value at `v` of the potential of a unit current from `u` to `w`. -/
lemma potential_value (hN : Network c lam) {u v w : V} {p : V → ℝ} (hp : IsUnitPotential c u w p)
    (hp0 : p w = 0) : p v = leg c w u v := by
  obtain ⟨q, hq, hq0⟩ := exists_potential hN v w
  have hsym : p v = q u := by
    have h := pairing hN.symm p q
    simp only [hp _, hq _, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq',
      mem_univ, if_true, hp0, hq0, sub_zero] at h
    exact h.symm
  have hf : IsUnitPotential c u v fun z => 1 * p z + (-1) * q z := fun z => by
    rw [lap_lin, hp, hq]; ring
  have h1 := R_eq hN hf
  have h2 := R_eq hN hp
  have h3 := R_eq hN hq
  rw [leg, R_symm hN w u, R_symm hN w v, h1, h2, h3, hp0, hq0]
  linarith

lemma leg_nonneg (hN : Network c lam) (u v w : V) : 0 ≤ leg c w u v := by
  obtain ⟨p, hp, hp0⟩ := exists_potential hN u w
  rw [← potential_value hN hp hp0]
  refine min_principle hN {w} (mem_singleton_self w) (fun z hz => by
    rw [mem_singleton.1 hz, hp0]) (fun y hy => ?_) v
  rw [hp, if_neg (fun h => hy (mem_singleton.2 h))]
  split_ifs <;> norm_num

lemma R_pos (hN : Network c lam) {u v : V} (huv : u ≠ v) : 0 < R c u v := by
  obtain ⟨p, hp, hp0⟩ := exists_potential hN u v
  have h0 : ∀ y, 0 ≤ p y := min_principle hN {v} (mem_singleton_self v) (fun z hz => by
    rw [mem_singleton.1 hz, hp0]) (fun y hy => by
      rw [hp, if_neg (fun h => hy (mem_singleton.2 h))]; split_ifs <;> norm_num)
  have h1 := R_eq hN hp
  rw [hp0, sub_zero] at h1
  rw [h1]
  refine lt_of_le_of_ne (h0 u) fun h => ?_
  have h2 := hp u
  rw [if_pos rfl, if_neg huv, sub_zero] at h2
  have h3 : lap c p u ≤ 0 := by
    unfold lap
    exact sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos (hN.nonneg u y) (by
      have := h0 y; linarith)
  linarith

lemma leg_add (hN : Network c lam) (u v w : V) : leg c u v w + leg c v u w = R c u v := by
  unfold leg; rw [R_symm hN v u]; ring

lemma leg_comm (hN : Network c lam) (u v w : V) : leg c u v w = leg c u w v := by
  unfold leg; rw [R_symm hN w v]; ring

lemma den_pos (hN : Network c lam) {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    0 < leg c u v w * leg c v u w + leg c v u w * leg c w u v + leg c w u v * leg c u v w := by
  have h1 := leg_nonneg hN v w u
  have h2 := leg_nonneg hN u w v
  have h3 := leg_nonneg hN u v w
  have a1 := leg_add hN u v w
  have a2 := leg_add hN u w v
  have a3 := leg_add hN v w u
  rw [leg_comm hN u w v] at a2
  rw [leg_comm hN v w u, leg_comm hN w v u] at a3
  have b1 := R_pos hN huv
  have b2 := R_pos hN huw
  have b3 := R_pos hN hvw
  rcases h3.eq_or_lt with h | h
  · rw [← h] at a2 a3 ⊢
    have c1 : 0 < leg c u v w := by linarith
    have c2 : 0 < leg c v u w := by linarith
    nlinarith [mul_pos c1 c2]
  · nlinarith [mul_nonneg h1 h2, mul_pos h b1]

/-- **The current through a vertex.** -/
lemma sum_abs_le (hN : Network c lam) {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {f : V → ℝ} (hf : IsUnitPotential c u v f) :
    ∑ y, c w y * |f w - f y| ≤ 2 * thr c u v w := by
  obtain ⟨p, hp, hp0⟩ := exists_potential hN u w
  obtain ⟨q, hq, hq0⟩ := exists_potential hN v w
  have hD := den_pos hN huv huw hvw
  have hX := leg_nonneg hN v w u
  have hY := leg_nonneg hN u w v
  have hZ := leg_nonneg hN u v w
  obtain ⟨X, hX'⟩ : ∃ X, X = leg c u v w := ⟨_, rfl⟩
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = leg c v u w := ⟨_, rfl⟩
  obtain ⟨Z, hZ'⟩ : ∃ Z, Z = leg c w u v := ⟨_, rfl⟩
  have hthr : thr c u v w = X * Y / (X * Y + Y * Z + Z * X) := by rw [hX', hY', hZ']; rfl
  rw [← hX'] at hX hD
  rw [← hY'] at hY hD
  rw [← hZ'] at hZ hD
  have pv : p v = Z := by rw [hZ']; exact potential_value hN hp hp0
  have qu : q u = Z := by
    rw [hZ', potential_value hN hq hq0, leg_comm hN]
  have pu : p u = X + Z := by
    have h1 := R_eq hN hp
    have h2 := leg_add hN u w v
    rw [leg_comm hN u w v, ← hX', ← hZ', h1, hp0] at h2; linarith
  have qv : q v = Y + Z := by
    have h1 := R_eq hN hq
    have h2 := leg_add hN v w u
    rw [leg_comm hN v w u, leg_comm hN w v u, ← hY', ← hZ', h1, hq0] at h2; linarith
  obtain ⟨D, hD'⟩ : ∃ D, D = X * Y + Y * Z + Z * X := ⟨_, rfl⟩
  rw [← hD'] at hD hthr
  let A : V → ℝ := fun z => X / D * (Y + Z) * p z + -(X / D * Z) * q z
  let B : V → ℝ := fun z => Y / D * (X + Z) * q z + -(Y / D * Z) * p z
  have hXD : 0 ≤ X / D := div_nonneg hX hD.le
  have hYD : 0 ≤ Y / D := div_nonneg hY hD.le
  have hA : ∀ z, 0 ≤ A z := min_principle hN {v, w} (z₀ := w) (by simp) (fun z hz => by
    rcases mem_insert.1 hz with h | h
    · simp only [A, h, pv, qv]; exact le_of_eq (by ring)
    · simp only [A, mem_singleton.1 h, hp0, hq0]; simp) (fun y hy => by
    have h1 : y ≠ v := fun h => hy (by simp [h])
    have h2 : y ≠ w := fun h => hy (by simp [h])
    simp only [A]; rw [lap_lin, hp, hq, if_neg h2, if_neg h1]
    split_ifs
    · have := mul_nonneg hXD (add_nonneg hY hZ); linarith
    · simp)
  have hB : ∀ z, 0 ≤ B z := min_principle hN {u, w} (z₀ := w) (by simp) (fun z hz => by
    rcases mem_insert.1 hz with h | h
    · simp only [B, h, pu, qu]; exact le_of_eq (by ring)
    · simp only [B, mem_singleton.1 h, hp0, hq0]; simp) (fun y hy => by
    have h1 : y ≠ u := fun h => hy (by simp [h])
    have h2 : y ≠ w := fun h => hy (by simp [h])
    simp only [B]; rw [lap_lin, hp, hq, if_neg h2, if_neg h1]
    split_ifs
    · have := mul_nonneg hYD (add_nonneg hX hZ); linarith
    · simp)
  have hAB : ∀ z, f w - f z = B z - A z := by
    intro z
    have hg : IsUnitPotential c u v fun z => 1 * p z + (-1) * q z := fun z => by
      rw [lap_lin, hp, hq]; ring
    have h1 := potential_unique hN hf hg w z
    simp only [hp0, hq0] at h1
    rw [h1]
    have e1 : X / D * (Y + Z) + Y / D * Z = 1 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hD.ne', hD']; ring
    have e2 : Y / D * (X + Z) + X / D * Z = 1 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hD.ne', hD']; ring
    simp only [A, B]
    linear_combination (p z) * e1 - (q z) * e2
  have sA : ∑ y, c w y * A y = X * Y / D := by
    have h1 : lap c A w = -(∑ y, c w y * A y) := by
      unfold lap; rw [← sum_neg_distrib]
      exact sum_congr rfl fun y _ => by simp only [A, hp0, hq0]; ring
    have h2 : lap c A w = -(X * Y / D) := by
      simp only [A]; rw [lap_lin, hp, hq, if_neg huw.symm, if_neg hvw.symm, if_pos rfl]; ring
    linarith
  have sB : ∑ y, c w y * B y = X * Y / D := by
    have h1 : lap c B w = -(∑ y, c w y * B y) := by
      unfold lap; rw [← sum_neg_distrib]
      exact sum_congr rfl fun y _ => by simp only [B, hp0, hq0]; ring
    have h2 : lap c B w = -(X * Y / D) := by
      simp only [B]; rw [lap_lin, hp, hq, if_neg huw.symm, if_neg hvw.symm, if_pos rfl]; ring
    linarith
  calc ∑ y, c w y * |f w - f y| ≤ ∑ y, (c w y * A y + c w y * B y) := by
        refine sum_le_sum fun y _ => ?_
        rw [hAB, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hN.nonneg w y)
        rw [abs_le]; constructor <;> linarith [hA y, hB y]
    _ = 2 * thr c u v w := by rw [sum_add_distrib, sA, sB, hthr]; ring

/-- The current that leaves the source, and the current that enters the sink. -/
lemma sum_abs_ends (hN : Network c lam) {u v : V} (huv : u ≠ v) {f : V → ℝ}
    (hf : IsUnitPotential c u v f) :
    ∑ y, c u y * |f u - f y| = 1 ∧ ∑ y, c v y * |f v - f y| = 1 := by
  have h1 : ∀ y, 0 ≤ f y - f v := min_principle hN {v} (mem_singleton_self v) (fun z hz => by
    rw [mem_singleton.1 hz, sub_self]) (fun y hy => by
      rw [lap_sub_const, hf, if_neg (fun h => hy (mem_singleton.2 h))]; split_ifs <;> norm_num)
  have h2 : ∀ y, 0 ≤ (-1) * f y + f u * 1 := min_principle hN {u} (mem_singleton_self u)
    (fun z hz => by rw [mem_singleton.1 hz]; linarith) (fun y hy => by
      rw [lap_lin (c := c) (-1) (f u) f (fun _ => 1) y, hf, if_neg (fun h => hy (mem_singleton.2 h))]
      have : lap c (fun _ => (1 : ℝ)) y = 0 := by simp [lap]
      rw [this]; split_ifs <;> norm_num)
  constructor
  · have h3 := hf u
    rw [if_pos rfl, if_neg huv, sub_zero] at h3
    rw [← h3]; unfold lap
    exact sum_congr rfl fun y _ => by rw [abs_of_nonneg (by linarith [h2 y])]
  · have h3 := hf v
    rw [if_pos rfl, if_neg huv.symm, zero_sub] at h3
    have h4 : ∑ y, c v y * |f v - f y| = - lap c f v := by
      unfold lap; rw [← sum_neg_distrib]
      exact sum_congr rfl fun y _ => by rw [abs_of_nonpos (by linarith [h1 y])]; ring
    rw [h4, h3]; ring

/-- Level sets: the total variation is at least `lam` times the difference of two values. -/
lemma coarea (hN : Network c lam) (g : V → ℝ) (x y : V) :
    2 * lam * (g x - g y) ≤ ∑ u, ∑ v, c u v * |g u - g v| := by
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card V = M + 1 := ⟨Fintype.card V - 1, by omega⟩
  let e : Fin (M + 1) ≃ V := (Fintype.equivFinOfCardEq hM).symm
  let σ : Fin (M + 1) ≃ V := (Tuple.sort (g ∘ e)).trans e
  have hmono : Monotone (g ∘ σ) := Tuple.monotone_sort (g ∘ e)
  let h : Fin (M + 1) × Fin (M + 1) → ℝ := fun p => c (σ p.1) (σ p.2) * |g (σ p.1) - g (σ p.2)|
  have h1 : (∑ u : V, ∑ v : V, c u v * |g u - g v|) = ∑ p, h p := by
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
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin (M + 1)) (Fin (M + 1)))]
    refine sum_congr rfl fun p _ => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, h, hN.symm (σ p.2),
      abs_sub_comm (g (σ p.2))]
  have h5 : lam * (g (σ (Fin.last M)) - g (σ 0)) ≤ ∑ p, (if p.1 < p.2 then h p else 0) := by
    have ht := ResistanceBound.telescope (g ∘ σ) 0 (Fin.last M) (Fin.zero_le _)
    simp only [Function.comp_apply] at ht
    rw [ht, mul_sum]
    have h6 : ∑ p, (if p.1 < p.2 then h p else 0)
        = ∑ p : Fin (M + 1) × Fin (M + 1), ∑ k : Fin M,
          if p.1.val ≤ k.val ∧ k.val < p.2.val then
            c (σ p.1) (σ p.2) * (g (σ k.succ) - g (σ k.castSucc)) else 0 := by
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : p.1 < p.2
      · rw [if_pos hp]
        have h7 := ResistanceBound.telescope (g ∘ σ) p.1 p.2 hp.le
        simp only [Function.comp_apply] at h7
        have h8 : g (σ p.1) ≤ g (σ p.2) := hmono hp.le
        simp only [h]
        rw [abs_sub_comm, abs_of_nonneg (by linarith), h7, mul_sum]
        exact sum_congr rfl fun k _ => by split_ifs <;> simp
      · rw [if_neg hp]
        symm
        refine sum_eq_zero fun k _ => if_neg fun hk => hp ?_
        rw [Fin.lt_def]; omega
    rw [h6, sum_comm]
    refine sum_le_sum fun k _ => ?_
    have hk : 0 ≤ g (σ k.succ) - g (σ k.castSucc) :=
      sub_nonneg.2 (hmono (Fin.castSucc_lt_succ).le)
    have : (0 : Fin (M + 1)).val ≤ k.val ∧ k.val < (Fin.last M).val := by simp
    rw [if_pos this]
    let S : Finset V := (univ.filter fun i : Fin (M + 1) => i.val ≤ k.val).map σ.toEmbedding
    have hS : S.Nonempty := ⟨σ 0, by simp [S]⟩
    have hSc : Sᶜ = (univ.filter fun i : Fin (M + 1) => k.val < i.val).map σ.toEmbedding := by
      ext v
      simp only [S, mem_compl, mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
      constructor
      · intro hv
        refine ⟨σ.symm v, ?_, by simp⟩
        by_contra hlt
        exact hv ⟨σ.symm v, not_lt.1 hlt, by simp⟩
      · rintro ⟨i, hi, rfl⟩ ⟨j, hj, hij⟩
        have := σ.injective hij
        rw [this] at hj; omega
    have hS' : Sᶜ.Nonempty := by
      rw [hSc]; exact ⟨σ (Fin.last M), by simp⟩
    have hcut := hN.cut S hS hS'
    have e1 : ∑ x ∈ S, ∑ y ∈ Sᶜ, c x y = ∑ p : Fin (M + 1) × Fin (M + 1),
        if p.1.val ≤ k.val ∧ k.val < p.2.val then c (σ p.1) (σ p.2) else 0 := by
      rw [hSc]
      simp only [S, sum_map, Equiv.coe_toEmbedding]
      rw [Fintype.sum_prod_type, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i.val ≤ k.val
      · simp only [hi, if_true, true_and]; rw [sum_filter]
      · simp [hi]
    calc lam * (g (σ k.succ) - g (σ k.castSucc))
        ≤ (∑ x ∈ S, ∑ y ∈ Sᶜ, c x y) * (g (σ k.succ) - g (σ k.castSucc)) :=
          mul_le_mul_of_nonneg_right hcut hk
      _ = _ := by
          rw [e1, sum_mul]; exact sum_congr rfl fun p _ => by split_ifs <;> simp
  have hx : g x ≤ g (σ (Fin.last M)) := by
    have := hmono (Fin.le_last (σ.symm x)); simpa using this
  have hy : g (σ 0) ≤ g y := by
    have := hmono (Fin.zero_le (σ.symm y)); simpa using this
  have h7 : lam * (g x - g y) ≤ lam * (g (σ (Fin.last M)) - g (σ 0)) :=
    mul_le_mul_of_nonneg_left (by linarith) hN.pos.le
  rw [h1, sum_congr rfl fun p _ => h2 p, sum_add_distrib, h3]
  linarith

/-- **Pointwise bound**: `lam * R u v ≤ 1 + ∑ w ≠ u, v, thr u v w`. -/
theorem resistance_le (hN : Network c lam) {u v : V} (huv : u ≠ v) :
    lam * R c u v ≤ 1 + ∑ w ∈ (univ.erase u).erase v, thr c u v w := by
  obtain ⟨f, hf, -⟩ := exists_potential hN u v
  have h1 := coarea hN f u v
  obtain ⟨h2, h3⟩ := sum_abs_ends hN huv hf
  have h4 : ∑ w, ∑ y, c w y * |f w - f y|
      = 1 + (1 + ∑ w ∈ (univ.erase u).erase v, ∑ y, c w y * |f w - f y|) := by
    rw [← add_sum_erase univ _ (mem_univ u), h2,
      ← add_sum_erase (univ.erase u) _ (mem_erase.2 ⟨huv.symm, mem_univ v⟩), h3]
  have h5 : ∑ w ∈ (univ.erase u).erase v, ∑ y, c w y * |f w - f y|
      ≤ ∑ w ∈ (univ.erase u).erase v, 2 * thr c u v w := sum_le_sum fun w hw => by
    have hw1 := mem_erase.1 hw
    have hw2 := mem_erase.1 hw1.2
    exact sum_abs_le hN huv hw2.1.symm hw1.1.symm hf
  rw [← mul_sum] at h5
  rw [h4, ← R_eq hN hf] at h1
  linarith

/-- The Kirchhoff index: the sum of the resistances over all unordered pairs. -/
noncomputable def kirchhoffIndex (c : V → V → ℝ) : ℝ := (∑ u, ∑ v, R c u v) / 2

lemma thr_cyclic (hN : Network c lam) {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    thr c u v w + thr c v w u + thr c w u v = 1 := by
  have hD := den_pos hN huv huw hvw
  unfold thr
  rw [leg_comm hN v w u, leg_comm hN w v u, leg_comm hN u w v]
  have e1 : leg c v u w * leg c w u v + leg c w u v * leg c u v w + leg c u v w * leg c v u w
      = leg c u v w * leg c v u w + leg c v u w * leg c w u v + leg c w u v * leg c u v w := by ring
  have e2 : leg c w u v * leg c u v w + leg c u v w * leg c v u w + leg c v u w * leg c w u v
      = leg c u v w * leg c v u w + leg c v u w * leg c w u v + leg c w u v * leg c u v w := by ring
  rw [e1, e2, ← add_div, ← add_div, div_eq_one_iff_eq hD.ne']

/-- **Main theorem.** If every cut of a network with `n` vertices has weight at least `lam > 0`, then
the sum of the effective resistances over all pairs of vertices is at most `(n ^ 3 - n) / (6 lam)`. -/
theorem kirchhoffIndex_le (hN : Network c lam) :
    kirchhoffIndex c ≤ ((Fintype.card V : ℝ) ^ 3 - Fintype.card V) / (6 * lam) := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card V := ⟨_, rfl⟩
  let t : V → V → V → ℝ := fun u v w => if u ≠ v ∧ u ≠ w ∧ v ≠ w then thr c u v w else 0
  let d : V → V → V → ℝ := fun u v w => if u ≠ v ∧ u ≠ w ∧ v ≠ w then 1 else 0
  have hrow : ∀ (F : V → V → V → ℝ) (u v : V), u ≠ v →
      ∑ w, (if u ≠ v ∧ u ≠ w ∧ v ≠ w then F u v w else 0)
        = ∑ w ∈ (univ.erase u).erase v, F u v w := by
    intro F u v huv
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨h2.symm, h1.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨huv, h2.symm, h1.symm⟩
  have hcnt : ∀ u v : V, u ≠ v → ∑ w, d u v w = n - 2 := by
    intro u v huv
    have := hrow (fun _ _ _ => 1) u v huv
    simp only [d]; rw [this, sum_const, nsmul_eq_mul, mul_one,
      card_erase_of_mem (mem_erase.2 ⟨huv.symm, mem_univ v⟩), card_erase_of_mem (mem_univ u),
      card_univ, hn]
    have : 2 ≤ Fintype.card V := by
      have := Fintype.one_lt_card_iff.2 ⟨u, v, huv⟩; omega
    rw [Nat.sub_sub, Nat.cast_sub this]; norm_num
  have hpair : ∀ a : ℝ, ∑ u : V, ∑ v : V, (if u ≠ v then a else 0) = n * (n - 1) * a := by
    intro a
    have : ∀ u : V, ∑ v : V, (if u ≠ v then a else 0) = (n - 1) * a := by
      intro u
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 1
      have h1 : (univ.filter fun v => u ≠ v) = univ.erase u := by
        ext v; simp [eq_comm]
      have h2 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨u⟩
      rw [h1, card_erase_of_mem (mem_univ u), card_univ, Nat.cast_sub h2, hn]; norm_num
    rw [sum_congr rfl fun u _ => this u, sum_const, card_univ, nsmul_eq_mul, ← hn]; ring
  have hT : 3 * ∑ u, ∑ v, ∑ w, t u v w = ∑ u, ∑ v, ∑ w, d u v w := by
    have r : ∀ F : V → V → V → ℝ, ∑ u, ∑ v, ∑ w, F v w u = ∑ u, ∑ v, ∑ w, F u v w := by
      intro F
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_comm
    have r1 := r t
    have r2 := (r fun u v w => t v w u).trans r1
    have r3 : ∑ u, ∑ v, ∑ w, d u v w
        = ∑ u, ∑ v, ∑ w, t u v w + ∑ u, ∑ v, ∑ w, t v w u + ∑ u, ∑ v, ∑ w, t w u v := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
      by_cases h : u ≠ v ∧ u ≠ w ∧ v ≠ w
      · have h2 : v ≠ w ∧ v ≠ u ∧ w ≠ u := ⟨h.2.2, h.1.symm, h.2.1.symm⟩
        have h3 : w ≠ u ∧ w ≠ v ∧ u ≠ v := ⟨h.2.1.symm, h.2.2.symm, h.1⟩
        simp only [t, d]
        rw [if_pos h, if_pos h, if_pos h2, if_pos h3]
        exact (thr_cyclic hN h.1 h.2.1 h.2.2).symm
      · have h2 : ¬ (v ≠ w ∧ v ≠ u ∧ w ≠ u) := fun g => h ⟨g.2.1.symm, g.2.2.symm, g.1⟩
        have h3 : ¬ (w ≠ u ∧ w ≠ v ∧ u ≠ v) := fun g => h ⟨g.2.2, g.1.symm, g.2.1.symm⟩
        simp only [t, d]
        rw [if_neg h, if_neg h, if_neg h2, if_neg h3]; ring
    rw [r3, r1, r2]; ring
  have hD : ∑ u, ∑ v, ∑ w, d u v w = n * (n - 1) * (n - 2) := by
    rw [← hpair]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases h : u = v
    · simp [d, h]
    · rw [if_pos h, hcnt u v h]
  have hsum : lam * ∑ u, ∑ v, R c u v ≤ n * (n - 1) * 1 + ∑ u, ∑ v, ∑ w, t u v w := by
    rw [← hpair, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    by_cases h : u = v
    · simp [t, h, R_self hN]
    · rw [if_pos h]
      have h1 := resistance_le hN h
      have h2 := hrow (thr c) u v h
      simp only [t]; rw [h2]; exact h1
  unfold kirchhoffIndex
  rw [← hn, le_div_iff₀ (by have := hN.pos; positivity)]
  nlinarith

/-! ### The path -/

/-- The path with vertices `0, …, n - 1` in which all conductances are `lam`. -/
def path (n : ℕ) (lam : ℝ) (i j : Fin n) : ℝ :=
  if i.val + 1 = j.val ∨ j.val + 1 = i.val then lam else 0

lemma path_network (n : ℕ) (hl : 0 < lam) : Network (path n lam) lam where
  symm x y := by unfold path; congr 1; rw [or_comm]
  nonneg x y := by unfold path; split_ifs <;> linarith
  pos := hl
  cut S hS hS' := by
    -- two consecutive vertices on different sides
    obtain ⟨i, j, hij, h⟩ : ∃ i j : Fin n, i.val + 1 = j.val ∧ ¬ (i ∈ S ↔ j ∈ S) := by
      by_contra hno
      push Not at hno
      obtain ⟨a, ha⟩ := hS
      obtain ⟨b, hb⟩ := hS'
      have key : ∀ k (hk : k < n), (⟨k, hk⟩ : Fin n) ∈ S ↔ (⟨0, by omega⟩ : Fin n) ∈ S := by
        intro k
        induction k with
        | zero => intro _; exact Iff.rfl
        | succ k ih =>
          intro hk
          exact (hno ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl).symm.trans (ih (by omega))
      exact (mem_compl.1 hb) ((key b.val b.isLt).2 ((key a.val a.isLt).1 ha))
    have hnn : ∀ x y : Fin n, 0 ≤ path n lam x y := fun x y => by
      unfold path; split_ifs <;> linarith
    have main : ∀ x y : Fin n, x ∈ S → y ∉ S → path n lam x y = lam →
        lam ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, path n lam x y := fun x y hx hy hxy => by
      calc lam = path n lam x y := hxy.symm
        _ ≤ ∑ y ∈ Sᶜ, path n lam x y :=
            single_le_sum (f := fun y => path n lam x y) (fun y _ => hnn x y) (mem_compl.2 hy)
        _ ≤ _ := single_le_sum (f := fun x => ∑ y ∈ Sᶜ, path n lam x y)
            (fun x _ => sum_nonneg fun y _ => hnn x y) hx
    by_cases hi : i ∈ S
    · have hj : j ∉ S := fun hj => h ⟨fun _ => hj, fun _ => hi⟩
      exact main i j hi hj (by unfold path; rw [if_pos (Or.inl hij)])
    · have hj : j ∈ S := by
        by_contra hj; exact h ⟨fun g => absurd g hi, fun g => absurd g hj⟩
      exact main j i hj hi (by unfold path; rw [if_pos (Or.inr hij)])

/-- Clamping to `[a, b]`. -/
def clamp (a b k : ℕ) : ℕ := max a (min b k)

lemma path_sum (n : ℕ) (F : ℕ → ℝ) (b : ℕ) (hb : b < n) (hF : ∀ k, b ≤ k → F (k + 1) = F k)
    (z : Fin n) : lap (path n lam) (fun i : Fin n => F i.val) z
      = lam * (F z.val - F (z.val + 1)) + lam * (F z.val - F (z.val - 1)) := by
  have h1 : ∀ y : Fin n, path n lam z y * (F z.val - F y.val)
      = (if z.val + 1 = y.val then lam * (F z.val - F (z.val + 1)) else 0)
        + (if y.val + 1 = z.val then lam * (F z.val - F (z.val - 1)) else 0) := by
    intro y
    unfold path
    by_cases h1 : z.val + 1 = y.val
    · have h2 : ¬ y.val + 1 = z.val := by omega
      rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero, h1]
    · by_cases h2 : y.val + 1 = z.val
      · have h3 : z.val - 1 = y.val := by omega
        rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_add, h3]
      · rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg h1, if_neg h2]; ring
  unfold lap
  rw [sum_congr rfl fun y _ => h1 y, sum_add_distrib]
  congr 1
  · by_cases h : z.val + 1 < n
    · rw [sum_eq_single (⟨z.val + 1, h⟩ : Fin n) (fun y _ hy => if_neg fun h2 => hy (Fin.ext h2.symm))
        (fun h2 => absurd (mem_univ _) h2)]
      simp
    · have h2 : F (z.val + 1) = F z.val := hF _ (by have := z.isLt; omega)
      rw [h2, sub_self, mul_zero]; simp
  · by_cases h : 1 ≤ z.val
    · rw [sum_eq_single (⟨z.val - 1, by omega⟩ : Fin n)
        (fun y _ hy => if_neg fun h2 => hy (Fin.ext (by simp only []; omega)))
        (fun h2 => absurd (mem_univ _) h2)]
      rw [if_pos (by simp only []; omega)]
    · have h2 : z.val - 1 = z.val := by omega
      rw [h2, sub_self, mul_zero]; simp

lemma path_R (n : ℕ) (hl : 0 < lam) (u v : Fin n) (huv : u.val ≤ v.val) :
    R (path n lam) u v = ((v.val : ℝ) - u.val) / lam := by
  let F : ℕ → ℝ := fun k => -(clamp u.val v.val k : ℝ) / lam
  have hf : IsUnitPotential (path n lam) u v (fun i : Fin n => F i.val) := by
    intro z
    rw [path_sum n F v.val v.isLt (fun k hk => by
      have : clamp u.val v.val (k + 1) = clamp u.val v.val k := by unfold clamp; omega
      simp only [F]; rw [this])]
    have h1 : clamp u.val v.val (z.val + 1) + clamp u.val v.val (z.val - 1) + (if z = v then 1 else 0)
        = 2 * clamp u.val v.val z.val + (if z = u then 1 else 0) := by
      simp only [Fin.ext_iff]; unfold clamp
      split_ifs <;> omega
    have h2 : (clamp u.val v.val (z.val + 1) : ℝ) + clamp u.val v.val (z.val - 1)
        + (if z = v then 1 else 0) = 2 * clamp u.val v.val z.val + (if z = u then 1 else 0) := by
      exact_mod_cast h1
    simp only [F]
    have h3 : ∀ a b : ℝ, lam * (-a / lam - -b / lam) = b - a := fun a b => by field_simp; ring
    rw [h3, h3]; linarith
  rw [R_eq (path_network n hl) hf]
  have h1 : clamp u.val v.val u.val = u.val := by unfold clamp; omega
  have h2 : clamp u.val v.val v.val = v.val := by unfold clamp; omega
  simp only [F]; rw [h1, h2]; ring

lemma sum_dist (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, |(i : ℝ) - j| = ((n : ℝ) ^ 3 - n) / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∀ n : ℕ, ∑ j ∈ range n, ((n : ℝ) - j) = n * (n + 1) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ]
        have : ∑ j ∈ range n, (((n + 1 : ℕ) : ℝ) - j) = ∑ j ∈ range n, ((n : ℝ) - j) + n := by
          rw [← sum_add_distrib.trans (congrArg _ (by simp : ∑ _j ∈ range n, (1 : ℝ) = n))]
          exact sum_congr rfl fun j _ => by push_cast; ring
        rw [this, ih]; push_cast; ring
    have h2 : ∑ j ∈ range n, |(n : ℝ) - j| = n * (n + 1) / 2 := by
      rw [← h1]
      refine sum_congr rfl fun j hj => abs_of_nonneg ?_
      have : (j : ℝ) ≤ n := by exact_mod_cast (mem_range.1 hj).le
      linarith
    have h3 : ∑ i ∈ range n, |(i : ℝ) - n| = n * (n + 1) / 2 := by
      rw [← h2]; exact sum_congr rfl fun j _ => abs_sub_comm _ _
    rw [sum_range_succ, sum_congr rfl fun i _ => sum_range_succ _ _, sum_add_distrib, ih,
      sum_range_succ, h2, h3]
    push_cast; simp; ring

/-- **Sharpness.** The bound is attained by the path. -/
theorem kirchhoffIndex_path (n : ℕ) (hl : 0 < lam) :
    kirchhoffIndex (path n lam) = ((n : ℝ) ^ 3 - n) / (6 * lam) := by
  have h1 : ∀ u v : Fin n, R (path n lam) u v = |(u.val : ℝ) - v.val| / lam := by
    intro u v
    rcases le_total u.val v.val with h | h
    · rw [path_R n hl u v h, abs_sub_comm, abs_of_nonneg]
      have : (u.val : ℝ) ≤ v.val := by exact_mod_cast h
      linarith
    · rw [R_symm (path_network n hl), path_R n hl v u h, abs_of_nonneg]
      have : (v.val : ℝ) ≤ u.val := by exact_mod_cast h
      linarith
  have h2 : ∑ u : Fin n, ∑ v : Fin n, |(u.val : ℝ) - v.val| = ((n : ℝ) ^ 3 - n) / 3 := by
    rw [← sum_dist, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, |(i : ℝ) - j|)]
    exact sum_congr rfl fun u _ => Fin.sum_univ_eq_sum_range (fun j => |(u.val : ℝ) - j|) n
  unfold kirchhoffIndex
  simp only [h1, ← sum_div]
  rw [h2]; field_simp; ring

end KirchhoffIndex

#print axioms KirchhoffIndex.resistance_le
#print axioms KirchhoffIndex.kirchhoffIndex_le
#print axioms KirchhoffIndex.kirchhoffIndex_path
