import ErdosGraph3.InducedNineRectangle

/-!
# The interval with four extra edges

Use a bridge in three residue classes of k. For k congruent to two
modulo four, identify an internal vertex of the marked path with
a clique vertex. This achieves the required order in all four classes.
-/

noncomputable section
namespace Bounds614.Nine
open Finset SimpleGraph Real
open scoped Classical

open Sum (inl inr)
open Assembly (Witness)
open Subdivision
open Junction (SafeAt share)

variable {P : Finset Cell} {A : Finset Branch} {j i : Fin 3}
  {k n m t r : ℕ}

variable {p : 40 ≤ k}

theorem safe (p : 40 ≤ k) : Safe (net k p) k := by
  intro A P h e b t u
  obtain ⟨l,w,_⟩ := sizes h e b u
  exact ⟨l,w⟩

theorem marked (p : 40 ≤ k) (i : residue k = 2) : SafeAt (net k p) k mark := by
  intro A P h e b t u
  obtain ⟨l,w,g⟩ := sizes h e b u
  exact ⟨l,g i,w⟩

theorem nine_witness (p : 40 ≤ k) (l : k + lengthSum k ≤ n+2) :
    Witness k n (target n k + 4) := by
  have v : Fintype.card Cell = 9 := by decide
  have u : Fintype.card Branch = 6 := by decide
  by_cases i : residue k = 2
  · refine share (net k p) (marked p i) (by decide) ?_
    rw [length_all,v,u,if_pos i]
    omega
  refine build (net k p) (safe p) (inl 0) (by decide) ?_
  rw [length_all,v,u,if_neg i]
  omega

theorem nine_exact (p : 3000 ≤ k) (l : k + lengthSum k ≤ n+2) (u : 11*n+33 < 38*k) :
    IsLeast (Orders n k) (n.choose 2 - (target n k + 4)) := by
  apply Assembly.minimal (nine_witness (by omega) l)
  intro G h
  simpa using Window.fifth_barrier h p (by simpa)

#print axioms safe
#print axioms marked
#print axioms nine_witness
#print axioms nine_exact
end Bounds614.Nine
