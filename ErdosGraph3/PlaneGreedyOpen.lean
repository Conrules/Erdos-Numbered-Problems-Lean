import ErdosGraph3.PlaneTrimTrace
import ErdosGraph3.PlaneRepairExtend

/-!
# Adding points under a fixed cap

A point is available if it belongs to no saturated block.
Each saturated block rules out at most one point on any
unsaturated block. This is where linearity enters.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T Q : Finset P} {a : P}
  {n k m H : ℕ} {α β x y z u v : ℝ} {f g : ℕ → ℝ}

variable [Fintype L]

variable [Fintype P]

def saturated (A : L → Finset P) (H : ℕ) (S : Finset P) :=
  univ.filter fun i => H ≤ hits A S i

def openSet (A : L → Finset P) (H : ℕ) (S : Finset P) :=
  univ \ combined A (saturated A H S)

omit [Fintype P] in
lemma mem_sat : i ∈ saturated A H S ↔ H ≤ hits A S i := by simp [saturated]

lemma can_add (e : a ∈ openSet A H S) (g : a ∈ A i) : hits A S i < H := by
  by_contra! b
  exact (mem_sdiff.mp e).2 (mem_combined.mpr ⟨i,mem_sat.mpr b,g⟩)

lemma available (h : Family A n) (v : hits A S i < H) :
    n ≤ (A i ∩ openSet A H S).card + (saturated A H S).card := by
  have b := h.trace_card (i := i) (U := saturated A H S) (by rw [mem_sat];omega)
  have w : A i ⊆ (A i ∩ openSet A H S) ∪ trace A i (saturated A H S) := by
    intro p e
    by_cases t : p ∈ combined A (saturated A H S)
    · exact mem_union_right _ (mem_inter.mpr ⟨e,t⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨e,mem_sdiff.mpr ⟨mem_univ _,t⟩⟩)
  rw [← h.uniform i]
  exact ((card_le_card w).trans (card_union_le _ _)).trans (Nat.add_le_add_left b _)

omit [Fintype P] [Fintype L] in
lemma up (A : L → Finset P) (i : L) (a : P) (S : Finset P) :
    hits A (insert a S) i ≤ hits A S i + if a ∈ A i then 1 else 0 := by
  have e := hit_union A S {a} i
  rwa [union_singleton,one_point] at e

lemma below (h : ∀ i, hits A S i ≤ H) (e : a ∈ openSet A H S) :
    ∀ i, hits A (insert a S) i ≤ H := by
  intro i
  refine (up _ _ _ _).trans ?_
  split
  · exact can_add e (by assumption)
  exact h i
#print axioms can_add
#print axioms available
#print axioms up
#print axioms below
end Bounds1159.Greedy
