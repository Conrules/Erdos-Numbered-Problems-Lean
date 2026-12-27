import ErdosGraph3.LatinTest
import Mathlib.Tactic.FinCases

/-!
# Partition the candidate pool by the first two values

The lists supplied to this test need not have any ordering. Every
admissible continuation must be present. Checking the second stage
one front row at a time bounds the memory used by kernel reduction.
-/

namespace Bounds811.Latin

def startAt (a : Row) (x y : I) : Test := fun i j =>
  (if i == 0 then j == x.val else if i == 1 then j == y.val else true) &&
    j != i && j != read a i

def localPool (a : Row) (x y : I) : List Row :=
  pool (startAt a x y) (fun b => triangle base b && triangle a b)

def check (a : Row) (s : List Row) (x y : I) : Bool :=
  (localPool a x y).all (fun b => s.contains b)

def Covers (a : Row) (s : List Row) := ∀ x y, check a s x y = true

theorem Covers.mem {a : Row} {s : List Row} (h : Covers a s) {x y : I}
    {b : Row} (hb : b ∈ localPool a x y) : b ∈ s :=
  List.contains_iff_mem.mp (List.all_eq_true.mp (h x y) b hb)

theorem eight (f : I → Prop) (h0 : f 0) (h1 : f 1) (h2 : f 2) (h3 : f 3)
    (h4 : f 4) (h5 : f 5) (h6 : f 6) (h7 : f 7) : ∀ i, f i := by
  intro i
  fin_cases i <;> assumption

def nextFails (s : List Row) (a : Row) : Bool :=
  dead 5 3 (s.filter fun b => 2 < read b 0 && compatible a b)

theorem sealed (front rest : List Row)
    (done : front.all (nextFails (front ++ rest)) = true)
    (later : rest.all (fun b => read b 0 != 2) = true) :
    dead 6 2 (front ++ rest) = true := by
  rw [dead]
  refine List.all_eq_true.mpr fun b hb => ?_
  split
  · rename_i eq
    rcases List.mem_append.mp hb with ha|hr
    · exact List.all_eq_true.mp done b ha
    · have bad := List.all_eq_true.mp later b hr
      simp_all
  · rfl

end Bounds811.Latin
