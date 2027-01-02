import ErdosGraph3.InducedTwelveNetwork

/-!
# The fifth interval for the complement

The six subdivided graphs with the prescribed lengths give
matching lower bounds at every point of the interval.
-/

noncomputable section
namespace Bounds614.Twelve
open Finset SimpleGraph Real
open scoped Classical

open Subdivision
open Cycles
open Junction (SafeAt share)
open Assembly (Witness)

variable {P Q J : Finset (Fin 12)} {A : Finset (Fin 8)} {k n t m : ℕ}


open Squares (toll)

theorem safe (p : 120 ≤ k) : Safe (net k p) k := by
  intro A P h e b t u
  obtain ⟨l,w,_⟩ := sizes h e b u
  exact ⟨l,w⟩

theorem marked (p : 120 ≤ k) (i : join (residue k)) : SafeAt (net k p) k mark := by
  intro A P h e b t u
  obtain ⟨l,w,g⟩ := sizes h e b u
  exact ⟨l,g i,w⟩

/-- A clique and a subdivision of the Wagner graph. In two residue
classes the clique shares an interior vertex of the marked chord.
In the four other classes we connect the two parts by a bridge. -/
theorem twelve_witness (p : 120 ≤ k) (l : k + toll k ≤ n+3) :
    Witness k n (target n k + 5) := by
  by_cases i : join (residue k)
  · refine share (net k p) (marked p i) (by decide) ?_
    rw [length_all,Fintype.card_fin,Fintype.card_fin,if_pos i]
    omega
  refine build (net k p) (safe p) 0 (by decide) ?_
  rw [length_all,Fintype.card_fin,Fintype.card_fin,if_neg i]
  omega

theorem twelve_exact (p : 3000 ≤ k) (l : k + toll k ≤ n+3) (u : 7*n+28 < 27*k) :
    IsLeast (Orders n k) (n.choose 2 - (target n k + 5)) := by
  apply Assembly.minimal (twelve_witness (by omega) l)
  intro G h
  simpa using Wide.sixth_barrier h p (by simpa)

#print axioms safe
#print axioms marked
#print axioms twelve_witness
#print axioms twelve_exact
end Bounds614.Twelve
