import ErdosGraph3.TreeTripleProduct
import Mathlib.Data.Fintype.BigOperators

/-!
# Labels for binary strings

Coordinates are numbered from the least significant bit upwards.
The splitting node remembers both the highest unequal bit and the
common prefix strictly above that bit.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

namespace Cube
variable {n h k : ℕ}

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Node (n : ℕ) := ℕ × Word n

def level (x y : Word n) : ℕ := (univ.filter (fun i => x i ≠ y i)).sup Fin.val

def mask (x : Word n) (h : ℕ) : Word n := fun j => if h < j.val then x j else false

def node (x y : Word n) : Node n := (level x y,mask x (level x y))

def Above (i : Fin n) (x y : Word n) := ∀ j : Fin n, i < j → x j = y j

def Before (x y : Word n) := ∃ i, Above i x y ∧ x i = false ∧ y i = true

variable {x y w q : Word n} {i j : Fin n} {b : Bool} {c : Finset (Word n) → Bool}

lemma level_at (a : Above i x y) (b : x i ≠ y i) : level x y = i.val := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j h
    exact le_of_not_gt fun g => (mem_filter.mp h).2 (a j g)
  exact Finset.le_sup (f := Fin.val) (mem_filter.mpr ⟨mem_univ _,b⟩)

lemma commute (x y : Word n) : level x y = level y x := by
  unfold level
  simp_rw [ne_comm (a := x _)]

lemma compare (d : x ≠ y) : Before x y ∨ Before y x := by
  have t : ∃ i, x i ≠ y i := Function.ne_iff.mp d
  let A := univ.filter (fun i => x i ≠ y i)
  have p : A.Nonempty := by simpa [A,Finset.Nonempty] using t
  let i := A.max' p
  have a : x i ≠ y i := (mem_filter.mp (max'_mem A p)).2
  have l : Above i x y := by
    intro j h
    exact of_not_not fun g => h.not_ge (le_max' A j (mem_filter.mpr ⟨mem_univ _,g⟩))
  have w : Above i y x := fun j h => (l j h).symm
  cases e : x i
  · exact .inl ⟨i,l,e,by rw [e] at a; simpa using a.symm⟩
  exact .inr ⟨i,w,by rw [e] at a; simpa using a.symm,e⟩
end Cube

#print axioms Cube.level_at
#print axioms Cube.compare
end Bounds564
