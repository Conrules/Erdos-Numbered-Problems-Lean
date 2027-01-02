import ErdosGraph3.InducedSquaresCube

/-!
# The four squares and eight pentagons of the Wagner graph

Count each square twice and each pentagon once. Each edge
occurs exactly six times in the resulting family.
-/

noncomputable section
namespace Bounds614.Squares
open Finset SimpleGraph Real
open scoped Classical

variable {c : Bool} {u : Fin 12 → ℕ} {a : ℕ}

lemma wagner0 (l : Loops false u a) :
    a ≤ u 0 + u 4 + u 8 + u 9 := by
  have h := l {0,4,8,9} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

lemma wagner1 (l : Loops false u a) :
    a ≤ u 1 + u 5 + u 9 + u 10 := by
  have h := l {1,5,9,10} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

lemma wagner2 (l : Loops false u a) :
    a ≤ u 2 + u 6 + u 10 + u 11 := by
  have h := l {2,6,10,11} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

lemma wagner3 (l : Loops false u a) :
    a ≤ u 3 + u 7 + u 11 + u 8 := by
  have h := l {3,7,11,8} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

lemma wagner4 (l : Loops false u a) :
    a ≤ u 0 + u 1 + u 2 + u 3 + u 8 := by
  have h := l {0,1,2,3,8} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

lemma wagner5 (l : Loops false u a) :
    a ≤ u 1 + u 2 + u 3 + u 4 + u 9 := by
  have h := l {1,2,3,4,9} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

lemma wagner6 (l : Loops false u a) :
    a ≤ u 2 + u 3 + u 4 + u 5 + u 10 := by
  have h := l {2,3,4,5,10} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

lemma wagner7 (l : Loops false u a) :
    a ≤ u 3 + u 4 + u 5 + u 6 + u 11 := by
  have h := l {3,4,5,6,11} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

lemma wagner8 (l : Loops false u a) :
    a ≤ u 4 + u 5 + u 6 + u 7 + u 8 := by
  have h := l {4,5,6,7,8} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

lemma wagner9 (l : Loops false u a) :
    a ≤ u 5 + u 6 + u 7 + u 0 + u 9 := by
  have h := l {5,6,7,0,9} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

lemma wagner10 (l : Loops false u a) :
    a ≤ u 6 + u 7 + u 0 + u 1 + u 10 := by
  have h := l {6,7,0,1,10} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

lemma wagner11 (l : Loops false u a) :
    a ≤ u 7 + u 0 + u 1 + u 2 + u 11 := by
  have h := l {7,0,1,2,11} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

def ringSum (u : Fin 12 → ℕ) := u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7

def chordSum (u : Fin 12 → ℕ) := u 8 + u 9 + u 10 + u 11

lemma split_cost (u : Fin 12 → ℕ) : total u = ringSum u + chordSum u := by
  rw [total_eq,ringSum,chordSum]
  simp [add_assoc]

lemma squares (l : Loops false u a) : 4*a ≤ ringSum u + 2*chordSum u := by
  rw [ringSum,chordSum]
  linarith only [wagner0 l,wagner1 l,wagner2 l,wagner3 l]

lemma pentagons (l : Loops false u a) : 8*a ≤ 4*ringSum u + 2*chordSum u := by
  rw [ringSum,chordSum]
  linarith only [wagner4 l,wagner5 l,wagner6 l,wagner7 l,wagner8 l,wagner9 l,wagner10 l,wagner11 l]

theorem wagner (l : Loops false u a) : 8*a ≤ 3*total u := by
  rw [split_cost]
  have := squares l
  have := pentagons l
  omega

theorem systolic (l : Loops c u a) : 8*a ≤ 3*total u := by
  cases c
  · exact wagner l
  have := cube l
  omega

#print axioms squares
#print axioms pentagons
#print axioms wagner
#print axioms systolic
end Bounds614.Squares
