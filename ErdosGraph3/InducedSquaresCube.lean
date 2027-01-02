import ErdosGraph3.InducedSquaresTransfer

/-!
# The six squares of a cube

Each edge lies in two square faces. Summing their inequalities
gives the total length bound.
-/

noncomputable section
namespace Bounds614.Squares
open Finset SimpleGraph Real
open scoped Classical

variable {c : Bool} {u : Fin 12 → ℕ} {a : ℕ}

lemma total_eq (u : Fin 12 → ℕ) :
    total u = u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 10 + u 11 := by
  have r : (univ : Finset (Fin 12)) = {0,1,2,3,4,5,6,7,8,9,10,11} := by decide
  rw [total,r]
  simp [sum_insert,add_assoc]

lemma cube0 (l : Loops true u a) :
    a ≤ u 0 + u 1 + u 2 + u 8 := by
  have h := l {0,1,2,8} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

lemma cube1 (l : Loops true u a) :
    a ≤ u 0 + u 6 + u 7 + u 9 := by
  have h := l {0,6,7,9} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

lemma cube2 (l : Loops true u a) :
    a ≤ u 1 + u 5 + u 9 + u 10 := by
  have h := l {1,5,9,10} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

lemma cube3 (l : Loops true u a) :
    a ≤ u 2 + u 3 + u 4 + u 10 := by
  have h := l {2,3,4,10} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

lemma cube4 (l : Loops true u a) :
    a ≤ u 3 + u 7 + u 8 + u 11 := by
  have h := l {3,7,8,11} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

lemma cube5 (l : Loops true u a) :
    a ≤ u 4 + u 5 + u 6 + u 11 := by
  have h := l {4,5,6,11} (by decide) (by decide)
  simpa [Finset.sum_insert,add_assoc] using h

theorem cube (l : Loops true u a) : 3*a ≤ total u := by
  rw [total_eq]
  linarith only [cube0 l,cube1 l,cube2 l,cube3 l,cube4 l,cube5 l]

#print axioms total_eq
#print axioms cube
end Bounds614.Squares
