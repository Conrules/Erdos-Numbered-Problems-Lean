import ErdosGraph3.InducedCoverLabels

/-!
# Covering every graph with a square

Combining the matching, residual paths and face ordering produces
one of the six certified patterns.
-/

noncomputable section
namespace Bounds614.Packing
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (star_card handshake to_pair)
open Bounds667.Growth (Floor)

open Bounds614.Metric

variable {U W R' : Finset V} {u v : V}

open Six

open Squares (Face Link List4)

theorem square_case (g : Ten G S) (s : Square G S) : Present G S := by
  obtain ⟨A,i,a⟩ := s
  let B := S \ A
  have d : Disjoint A B := Finset.disjoint_left.mpr fun _ j b => (mem_sdiff.mp b).2 j
  have y : A ∪ B = S := union_sdiff_of_subset i
  have z : Ten G (A ∪ B) := by rwa [y]
  obtain ⟨T,u,v,f,r,l⟩ := rest z d a
  have w : ∃ p, List4 T p ∧ Front G u v p := by
    by_cases e : G.Adj u v
    · exact front_adj g sdiff_subset r e
    exact front_apart g sdiff_subset r e
  obtain ⟨p,t,h₁,h₂,h₃,h₄,h₅,c⟩ := w
  let q := f ∘ p
  have j : List4 A q := ⟨fun x y h => t.inj (l.inj (t.inside x) (t.inside y) h),
    fun x => l.target _ (t.inside x)⟩
  have b := reach r a t j
  rw [y] at b
  obtain ⟨m,o⟩ := covered g.size b
  have h (x : Fin 4) : G.Adj (p x) (q x) := l.join _ (t.inside x)
  refine ⟨_,m,o,Or.inl ⟨?_,?_,last a j⟩⟩
  · exact ⟨h₁,h₂,h₃,h₄,h₅,h 0,h 1,h 2,h 3⟩
  exact c

#print axioms square_case
end Bounds614.Packing
