import ErdosGraph3.CubePolynomial
import ErdosGraph3.CubeRamsey
import Mathlib.Data.Fintype.Pi

/-!
# Coloring a set of coordinates by ordered coefficients

For a set T of cardinality m, record the coefficients indexed
by T minus one pivot. Each entry is placed at the rank of the
pivot within T. In particular, replacing one index on the same
side of the pivot does not move the entry.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {T : Finset V} {i j : V}

def pos (T : Finset V) (i : V) := (T.filter (· < i)).card

theorem pos_lt (hi : i ∈ T) : pos T i < T.card :=
  card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨i,hi,by simp⟩)

theorem pos_strict (hi : i ∈ T) (h : i < j) : pos T i < pos T j := by
  have sub : T.filter (· < i) ⊆ T.filter (· < j) := by
    intro b hb
    have t := mem_filter.mp hb
    exact mem_filter.mpr ⟨t.1,t.2.trans h⟩
  exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,by simp⟩)

theorem pos_ne (hi : i ∈ T) (hj : j ∈ T) (h : i ≠ j) : pos T i ≠ pos T j := by
  rcases lt_or_gt_of_ne h with e|e
  · exact (pos_strict hi e).ne
  · exact (pos_strict hj e).ne'

theorem pos_add {u : V} (hu : u ∉ T) :
    pos (insert u T) i = pos T i + if u < i then 1 else 0 := by
  unfold pos
  rw [filter_insert]
  by_cases e : u < i
  · rw [if_pos e,if_pos e,card_insert_of_notMem (by simp [hu])]
  · rw [if_neg e,if_neg e,Nat.add_zero]

abbrev Palette (m : ℕ) := Fin m → ZMod 2

def color (m : ℕ) (a : Rules V) (T : Finset V) : Palette m :=
  fun r => ∑ i ∈ T, if pos T i = r.val then a i (T.erase i) else 0

theorem color_at (a : Rules V) {m : ℕ} (hi : i ∈ T)
    (r : Fin m) (hr : pos T i = r.val) :
    color m a T r = a i (T.erase i) := by
  unfold color
  rw [sum_eq_single_of_mem i hi,if_pos hr]
  intro j hj g
  rw [if_neg (show pos T j ≠ r.val by rw [← hr]; exact pos_ne hj hi g)]

theorem color_pair (a : Rules V) {m : ℕ} {U : Finset V} (hi : i ∈ T) (hj : i ∈ U)
    (h : T.card = m) (e : pos T i = pos U i) (z : color m a T = color m a U) :
    a i (T.erase i) = a i (U.erase i) := by
  let r : Fin m := ⟨pos T i,(pos_lt hi).trans_eq h⟩
  rw [← color_at a hi r rfl,← color_at a hj r e.symm,z]

#print axioms color_at
#print axioms color_pair
end Bounds86
