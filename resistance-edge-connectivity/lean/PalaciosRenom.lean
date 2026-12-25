import ResistanceBound
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.CharZero

/-!
# The Palacios–Renom conjecture on the multiplicative degree-Kirchhoff index is false

`R*(G) = ∑_{x<y} d_x d_y R_xy`. J. L. Palacios and J. M. Renom (2011) conjectured that among connected
graphs on `n = 3k` vertices the largest value is attained by the barbell made of two cliques of order
`k` joined by a path with `k` inner vertices. Here other barbells are shown to be better for
`n = 6, 9, 12, 15, 18`.

Method: a grounded Green matrix `g` over `ℤ` with a common denominator `D` is checked by the kernel.
-/

open Finset SimpleGraph Matrix

namespace ResistanceBound

/-- Multiplicative degree-Kirchhoff index (half the sum over ordered pairs). -/
noncomputable def degreeKirchhoff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (∑ x, ∑ y, (G.degree x : ℝ) * G.degree y * effectiveResistance G x y) / 2

/-- The barbell on `a + N + b` vertices `0, 1, 2, …`: the first `a` and the last `b` vertices form
cliques, and consecutive vertices are adjacent. -/
def barbell (a N b : ℕ) : SimpleGraph (Fin (a + N + b)) where
  Adj i j := i ≠ j ∧ ((i.val < a ∧ j.val < a) ∨ (a + N ≤ i.val ∧ a + N ≤ j.val) ∨
    i.val + 1 = j.val ∨ j.val + 1 = i.val)
  symm := ⟨fun i j h => by
    refine ⟨h.1.symm, ?_⟩
    have := h.2
    omega⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance (a N b : ℕ) : DecidableRel (barbell a N b).Adj := fun i j => by
  unfold barbell; infer_instance

lemma barbell_connected (a N b : ℕ) (h : 0 < a + N + b) : (barbell a N b).Connected := by
  have h0 : ∀ k (hk : k < a + N + b), (barbell a N b).Reachable ⟨0, h⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.rfl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (Adj.reachable ?_)
      exact ⟨by simp [Fin.ext_iff], Or.inr (Or.inr (Or.inl rfl))⟩
  have : Nonempty (Fin (a + N + b)) := ⟨⟨0, h⟩⟩
  exact ⟨fun u v => (h0 u.val u.isLt).symm.trans (h0 v.val v.isLt)⟩

/-- If the columns of `g / D` are potentials for unit currents from `x` to a fixed vertex `o`, the
index is a finite integer sum. -/
theorem degreeKirchhoff_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (o : Fin n) (D : ℤ) (hD : D ≠ 0) (g : Fin n → Fin n → ℤ)
    (hg : ∀ x i, (∑ j, if G.Adj i j then g i x - g j x else 0)
      = D * ((if i = x then 1 else 0) - (if i = o then 1 else 0)))
    (S : ℤ) (hS : ∑ x, ∑ y, (∑ j, if G.Adj x j then (1 : ℤ) else 0) *
      (∑ j, if G.Adj y j then (1 : ℤ) else 0) * (g x x - g x y - g y x + g y y) = S) :
    degreeKirchhoff G = S / (2 * D) := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have hpot : ∀ x y, IsUnitPotential G x y (fun i => ((g i x : ℝ) - g i y) / D) := by
    intro x y
    funext i
    rw [lapMatrix_mulVec_apply, degree_eq_sum_if_adj, sum_mul]
    have hn : G.neighborFinset i = univ.filter (G.Adj i) := by ext j; simp
    rw [hn, sum_filter, ← sum_sub_distrib]
    have h1 : ∀ x, (∑ j, if G.Adj i j then (g i x : ℝ) - g j x else 0)
        = D * ((if i = x then 1 else 0) - (if i = o then 1 else 0)) := by
      intro x; exact_mod_cast hg x i
    have h2 : ∀ j, ((if G.Adj i j then (1 : ℝ) else 0) * (((g i x : ℝ) - g i y) / D)
        - if G.Adj i j then ((g j x : ℝ) - g j y) / D else 0)
        = ((if G.Adj i j then (g i x : ℝ) - g j x else 0)
          - (if G.Adj i j then (g i y : ℝ) - g j y else 0)) / D := by
      intro j; split_ifs <;> ring
    rw [sum_congr rfl fun j _ => h2 j, ← sum_div, sum_sub_distrib, h1, h1]
    simp only [Pi.sub_apply, Pi.single_apply]
    field_simp
    ring
  have hR : ∀ x y, effectiveResistance G x y = ((g x x : ℝ) - g x y - g y x + g y y) / D := by
    intro x y; rw [effectiveResistance_eq hG (hpot x y)]; ring
  have hd : ∀ x, (G.degree x : ℝ) = ((∑ j, if G.Adj x j then (1 : ℤ) else 0 : ℤ) : ℝ) := by
    intro x; rw [degree_eq_sum_if_adj]; push_cast; rfl
  unfold degreeKirchhoff
  simp_rw [hR, hd]
  rw [← hS]
  push_cast
  rw [eq_div_iff (by positivity), div_mul_eq_mul_div, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0),
    sum_mul, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  field_simp

def g_2_2_2 : Fin 6 → Fin 6 → ℤ :=
  ![![5, 4, 3, 2, 1, 0],
    ![4, 4, 3, 2, 1, 0],
    ![3, 3, 3, 2, 1, 0],
    ![2, 2, 2, 2, 1, 0],
    ![1, 1, 1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0]]

theorem index_2_2_2 : degreeKirchhoff (barbell 2 2 2) = 170 / (2 * 1) := by
  have := degreeKirchhoff_eq (barbell 2 2 2) (barbell_connected _ _ _ (by norm_num))
    (Fin.last 5) 1 (by norm_num) g_2_2_2 (by decide +kernel) 170 (by decide +kernel)
  rw [this]; norm_num

def g_3_0_3 : Fin 6 → Fin 6 → ℤ :=
  ![![7, 6, 5, 2, 1, 0],
    ![6, 7, 5, 2, 1, 0],
    ![5, 5, 5, 2, 1, 0],
    ![2, 2, 2, 2, 1, 0],
    ![1, 1, 1, 1, 2, 0],
    ![0, 0, 0, 0, 0, 0]]

theorem index_3_0_3 : degreeKirchhoff (barbell 3 0 3) = 646 / (2 * 3) := by
  have := degreeKirchhoff_eq (barbell 3 0 3) (barbell_connected _ _ _ (by norm_num))
    (Fin.last 5) 3 (by norm_num) g_3_0_3 (by decide +kernel) 646 (by decide +kernel)
  rw [this]; norm_num

def g_3_3_3 : Fin 9 → Fin 9 → ℤ :=
  ![![16, 15, 14, 11, 8, 5, 2, 1, 0],
    ![15, 16, 14, 11, 8, 5, 2, 1, 0],
    ![14, 14, 14, 11, 8, 5, 2, 1, 0],
    ![11, 11, 11, 11, 8, 5, 2, 1, 0],
    ![8, 8, 8, 8, 8, 5, 2, 1, 0],
    ![5, 5, 5, 5, 5, 5, 2, 1, 0],
    ![2, 2, 2, 2, 2, 2, 2, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem index_3_3_3 : degreeKirchhoff (barbell 3 3 3) = 2824 / (2 * 3) := by
  have := degreeKirchhoff_eq (barbell 3 3 3) (barbell_connected _ _ _ (by norm_num))
    (Fin.last 8) 3 (by norm_num) g_3_3_3 (by decide +kernel) 2824 (by decide +kernel)
  rw [this]; norm_num

def g_4_1_4 : Fin 9 → Fin 9 → ℤ :=
  ![![12, 11, 11, 10, 6, 2, 1, 1, 0],
    ![11, 12, 11, 10, 6, 2, 1, 1, 0],
    ![11, 11, 12, 10, 6, 2, 1, 1, 0],
    ![10, 10, 10, 10, 6, 2, 1, 1, 0],
    ![6, 6, 6, 6, 6, 2, 1, 1, 0],
    ![2, 2, 2, 2, 2, 2, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1, 2, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem index_4_1_4 : degreeKirchhoff (barbell 4 1 4) = 4704 / (2 * 4) := by
  have := degreeKirchhoff_eq (barbell 4 1 4) (barbell_connected _ _ _ (by norm_num))
    (Fin.last 8) 4 (by norm_num) g_4_1_4 (by decide +kernel) 4704 (by decide +kernel)
  rw [this]; norm_num

def g_4_4_4 : Fin 12 → Fin 12 → ℤ :=
  ![![24, 23, 23, 22, 18, 14, 10, 6, 2, 1, 1, 0],
    ![23, 24, 23, 22, 18, 14, 10, 6, 2, 1, 1, 0],
    ![23, 23, 24, 22, 18, 14, 10, 6, 2, 1, 1, 0],
    ![22, 22, 22, 22, 18, 14, 10, 6, 2, 1, 1, 0],
    ![18, 18, 18, 18, 18, 14, 10, 6, 2, 1, 1, 0],
    ![14, 14, 14, 14, 14, 14, 10, 6, 2, 1, 1, 0],
    ![10, 10, 10, 10, 10, 10, 10, 6, 2, 1, 1, 0],
    ![6, 6, 6, 6, 6, 6, 6, 6, 2, 1, 1, 0],
    ![2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem index_4_4_4 : degreeKirchhoff (barbell 4 4 4) = 13256 / (2 * 4) := by
  have := degreeKirchhoff_eq (barbell 4 4 4) (barbell_connected _ _ _ (by norm_num))
    (Fin.last 11) 4 (by norm_num) g_4_4_4 (by decide +kernel) 13256 (by decide +kernel)
  rw [this]; norm_num

def g_5_2_5 : Fin 12 → Fin 12 → ℤ :=
  ![![19, 18, 18, 18, 17, 12, 7, 2, 1, 1, 1, 0],
    ![18, 19, 18, 18, 17, 12, 7, 2, 1, 1, 1, 0],
    ![18, 18, 19, 18, 17, 12, 7, 2, 1, 1, 1, 0],
    ![18, 18, 18, 19, 17, 12, 7, 2, 1, 1, 1, 0],
    ![17, 17, 17, 17, 17, 12, 7, 2, 1, 1, 1, 0],
    ![12, 12, 12, 12, 12, 12, 7, 2, 1, 1, 1, 0],
    ![7, 7, 7, 7, 7, 7, 7, 2, 1, 1, 1, 0],
    ![2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem index_5_2_5 : degreeKirchhoff (barbell 5 2 5) = 20398 / (2 * 5) := by
  have := degreeKirchhoff_eq (barbell 5 2 5) (barbell_connected _ _ _ (by norm_num))
    (Fin.last 11) 5 (by norm_num) g_5_2_5 (by decide +kernel) 20398 (by decide +kernel)
  rw [this]; norm_num

def g_5_5_5 : Fin 15 → Fin 15 → ℤ :=
  ![![34, 33, 33, 33, 32, 27, 22, 17, 12, 7, 2, 1, 1, 1, 0],
    ![33, 34, 33, 33, 32, 27, 22, 17, 12, 7, 2, 1, 1, 1, 0],
    ![33, 33, 34, 33, 32, 27, 22, 17, 12, 7, 2, 1, 1, 1, 0],
    ![33, 33, 33, 34, 32, 27, 22, 17, 12, 7, 2, 1, 1, 1, 0],
    ![32, 32, 32, 32, 32, 27, 22, 17, 12, 7, 2, 1, 1, 1, 0],
    ![27, 27, 27, 27, 27, 27, 22, 17, 12, 7, 2, 1, 1, 1, 0],
    ![22, 22, 22, 22, 22, 22, 22, 17, 12, 7, 2, 1, 1, 1, 0],
    ![17, 17, 17, 17, 17, 17, 17, 17, 12, 7, 2, 1, 1, 1, 0],
    ![12, 12, 12, 12, 12, 12, 12, 12, 12, 7, 2, 1, 1, 1, 0],
    ![7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 2, 1, 1, 1, 0],
    ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem index_5_5_5 : degreeKirchhoff (barbell 5 5 5) = 45236 / (2 * 5) := by
  have := degreeKirchhoff_eq (barbell 5 5 5) (barbell_connected _ _ _ (by norm_num))
    (Fin.last 14) 5 (by norm_num) g_5_5_5 (by decide +kernel) 45236 (by decide +kernel)
  rw [this]; norm_num

def g_6_3_6 : Fin 15 → Fin 15 → ℤ :=
  ![![28, 27, 27, 27, 27, 26, 20, 14, 8, 2, 1, 1, 1, 1, 0],
    ![27, 28, 27, 27, 27, 26, 20, 14, 8, 2, 1, 1, 1, 1, 0],
    ![27, 27, 28, 27, 27, 26, 20, 14, 8, 2, 1, 1, 1, 1, 0],
    ![27, 27, 27, 28, 27, 26, 20, 14, 8, 2, 1, 1, 1, 1, 0],
    ![27, 27, 27, 27, 28, 26, 20, 14, 8, 2, 1, 1, 1, 1, 0],
    ![26, 26, 26, 26, 26, 26, 20, 14, 8, 2, 1, 1, 1, 1, 0],
    ![20, 20, 20, 20, 20, 20, 20, 14, 8, 2, 1, 1, 1, 1, 0],
    ![14, 14, 14, 14, 14, 14, 14, 14, 8, 2, 1, 1, 1, 1, 0],
    ![8, 8, 8, 8, 8, 8, 8, 8, 8, 2, 1, 1, 1, 1, 0],
    ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem index_6_3_6 : degreeKirchhoff (barbell 6 3 6) = 65848 / (2 * 6) := by
  have := degreeKirchhoff_eq (barbell 6 3 6) (barbell_connected _ _ _ (by norm_num))
    (Fin.last 14) 6 (by norm_num) g_6_3_6 (by decide +kernel) 65848 (by decide +kernel)
  rw [this]; norm_num

def g_6_6_6 : Fin 18 → Fin 18 → ℤ :=
  ![![46, 45, 45, 45, 45, 44, 38, 32, 26, 20, 14, 8, 2, 1, 1, 1, 1, 0],
    ![45, 46, 45, 45, 45, 44, 38, 32, 26, 20, 14, 8, 2, 1, 1, 1, 1, 0],
    ![45, 45, 46, 45, 45, 44, 38, 32, 26, 20, 14, 8, 2, 1, 1, 1, 1, 0],
    ![45, 45, 45, 46, 45, 44, 38, 32, 26, 20, 14, 8, 2, 1, 1, 1, 1, 0],
    ![45, 45, 45, 45, 46, 44, 38, 32, 26, 20, 14, 8, 2, 1, 1, 1, 1, 0],
    ![44, 44, 44, 44, 44, 44, 38, 32, 26, 20, 14, 8, 2, 1, 1, 1, 1, 0],
    ![38, 38, 38, 38, 38, 38, 38, 32, 26, 20, 14, 8, 2, 1, 1, 1, 1, 0],
    ![32, 32, 32, 32, 32, 32, 32, 32, 26, 20, 14, 8, 2, 1, 1, 1, 1, 0],
    ![26, 26, 26, 26, 26, 26, 26, 26, 26, 20, 14, 8, 2, 1, 1, 1, 1, 0],
    ![20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 14, 8, 2, 1, 1, 1, 1, 0],
    ![14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 8, 2, 1, 1, 1, 1, 0],
    ![8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 2, 1, 1, 1, 1, 0],
    ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem index_6_6_6 : degreeKirchhoff (barbell 6 6 6) = 125452 / (2 * 6) := by
  have := degreeKirchhoff_eq (barbell 6 6 6) (barbell_connected _ _ _ (by norm_num))
    (Fin.last 17) 6 (by norm_num) g_6_6_6 (by decide +kernel) 125452 (by decide +kernel)
  rw [this]; norm_num

def g_7_4_7 : Fin 18 → Fin 18 → ℤ :=
  ![![39, 38, 38, 38, 38, 38, 37, 30, 23, 16, 9, 2, 1, 1, 1, 1, 1, 0],
    ![38, 39, 38, 38, 38, 38, 37, 30, 23, 16, 9, 2, 1, 1, 1, 1, 1, 0],
    ![38, 38, 39, 38, 38, 38, 37, 30, 23, 16, 9, 2, 1, 1, 1, 1, 1, 0],
    ![38, 38, 38, 39, 38, 38, 37, 30, 23, 16, 9, 2, 1, 1, 1, 1, 1, 0],
    ![38, 38, 38, 38, 39, 38, 37, 30, 23, 16, 9, 2, 1, 1, 1, 1, 1, 0],
    ![38, 38, 38, 38, 38, 39, 37, 30, 23, 16, 9, 2, 1, 1, 1, 1, 1, 0],
    ![37, 37, 37, 37, 37, 37, 37, 30, 23, 16, 9, 2, 1, 1, 1, 1, 1, 0],
    ![30, 30, 30, 30, 30, 30, 30, 30, 23, 16, 9, 2, 1, 1, 1, 1, 1, 0],
    ![23, 23, 23, 23, 23, 23, 23, 23, 23, 16, 9, 2, 1, 1, 1, 1, 1, 0],
    ![16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 9, 2, 1, 1, 1, 1, 1, 0],
    ![9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2, 1, 1, 1, 1, 1, 0],
    ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem index_7_4_7 : degreeKirchhoff (barbell 7 4 7) = 175094 / (2 * 7) := by
  have := degreeKirchhoff_eq (barbell 7 4 7) (barbell_connected _ _ _ (by norm_num))
    (Fin.last 17) 7 (by norm_num) g_7_4_7 (by decide +kernel) 175094 (by decide +kernel)
  rw [this]; norm_num

/-- `n = 6`: the conjectured maximizer is beaten. -/
theorem palacios_renom_false_6 : (barbell 3 0 3).Connected ∧
    degreeKirchhoff (barbell 2 2 2) < degreeKirchhoff (barbell 3 0 3) := by
  refine ⟨barbell_connected _ _ _ (by norm_num), ?_⟩
  rw [index_2_2_2, index_3_0_3]; norm_num

/-- `n = 9`: the conjectured maximizer is beaten. -/
theorem palacios_renom_false_9 : (barbell 4 1 4).Connected ∧
    degreeKirchhoff (barbell 3 3 3) < degreeKirchhoff (barbell 4 1 4) := by
  refine ⟨barbell_connected _ _ _ (by norm_num), ?_⟩
  rw [index_3_3_3, index_4_1_4]; norm_num

/-- `n = 12`: the conjectured maximizer is beaten. -/
theorem palacios_renom_false_12 : (barbell 5 2 5).Connected ∧
    degreeKirchhoff (barbell 4 4 4) < degreeKirchhoff (barbell 5 2 5) := by
  refine ⟨barbell_connected _ _ _ (by norm_num), ?_⟩
  rw [index_4_4_4, index_5_2_5]; norm_num

/-- `n = 15`: the conjectured maximizer is beaten. -/
theorem palacios_renom_false_15 : (barbell 6 3 6).Connected ∧
    degreeKirchhoff (barbell 5 5 5) < degreeKirchhoff (barbell 6 3 6) := by
  refine ⟨barbell_connected _ _ _ (by norm_num), ?_⟩
  rw [index_5_5_5, index_6_3_6]; norm_num

/-- `n = 18`: the conjectured maximizer is beaten. -/
theorem palacios_renom_false_18 : (barbell 7 4 7).Connected ∧
    degreeKirchhoff (barbell 6 6 6) < degreeKirchhoff (barbell 7 4 7) := by
  refine ⟨barbell_connected _ _ _ (by norm_num), ?_⟩
  rw [index_6_6_6, index_7_4_7]; norm_num

end ResistanceBound

#print axioms ResistanceBound.palacios_renom_false_9
#print axioms ResistanceBound.palacios_renom_false_18
