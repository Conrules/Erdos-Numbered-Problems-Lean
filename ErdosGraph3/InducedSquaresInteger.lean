import ErdosGraph3.InducedSquaresWagner

/-!
# A strict bound for odd girth parameters

Pair the chords in two disjoint blocks. At odd thresholds each
block contributes a strict integral gain.
-/

noncomputable section
namespace Bounds614.Squares
open Finset SimpleGraph Real
open scoped Classical

variable {c : Bool} {u : Fin 12 → ℕ} {a : ℕ}

/-- A square and the four pentagons through its chords. With the
square taken twice, the weighted sum is even. Equality would force
both pairs of opposite square edges to have equal weights. -/
lemma block {x y z w m n : ℕ} (o : Odd a) (s : a ≤ x+y+z+w)
    (p : a ≤ x+m+z) (q : a ≤ y+n+z) (r : a ≤ y+m+w) (t : a ≤ x+n+w) :
    3*a+1 ≤ 2*(x+y+z+w)+m+n := by
  obtain ⟨b,h⟩ := o
  by_contra! v
  have e : x+y+z+w = a := by omega
  have f : x+m+z = a := by omega
  have g : y+n+z = a := by omega
  have i : y+m+w = a := by omega
  have j : x+n+w = a := by omega
  have u : z = w := by omega
  have l : x = y := by omega
  omega

lemma odd_first (l : Loops false u a) (o : Odd a) :
    3*a+1 ≤ 2*(u 0+u 4+u 8+u 9)+(u 1+u 2+u 3)+(u 5+u 6+u 7) := by
  apply block o (wagner0 l)
  · linarith only [wagner4 l]
  · linarith only [wagner8 l]
  · linarith only [wagner5 l]
  · linarith only [wagner9 l]

lemma odd_last (l : Loops false u a) (o : Odd a) :
    3*a+1 ≤ 2*(u 2+u 6+u 10+u 11)+(u 3+u 4+u 5)+(u 7+u 0+u 1) := by
  apply block o (wagner2 l)
  · linarith only [wagner6 l]
  · linarith only [wagner10 l]
  · linarith only [wagner7 l]
  · linarith only [wagner11 l]

theorem odd_cost (l : Loops c u a) (o : Odd a) (v : 2 ≤ a) :
    8*a+2 ≤ 3*total u := by
  cases c
  · rw [total_eq]
    linarith only [odd_first l o,odd_last l o,wagner1 l,wagner3 l]
  have := cube l
  omega

#print axioms block
#print axioms odd_cost
end Bounds614.Squares
