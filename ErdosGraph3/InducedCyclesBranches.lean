import ErdosGraph3.InducedCyclesShrink

/-!
# Bounds through n = 3k

We combine the first four obstructions to extra edges in the complement.
The weighted arguments for ranks four, five and six are independent
of the ambient size restriction in the graph reduction.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

theorem rank_four (p : Pairs F) (d : Dense F 3) (l : Long z F k) (h : Covers F H) :
    9*k ≤ 2*weight z H := by
  obtain ⟨_,_,a,b,c,u,e⟩ := shrink (r:=2) p d l h
  have := cover_bound a b c u
  omega

theorem rank_five (p : Pairs F) (d : Dense F 4) (l : Long z F k) (h : Covers F H) :
    54*k ≤ 11*weight z H := by
  obtain ⟨_,_,a,b,c,u,e⟩ := shrink (r:=3) p d l h
  have := rank_four a b c u
  omega

theorem rank_six (p : Pairs F) (d : Dense F 5) (l : Long z F k) (h : Covers F H) :
    405*k ≤ 77*weight z H := by
  obtain ⟨_,_,a,b,c,u,e⟩ := shrink (r:=4) p d l h
  have := rank_five a b c u
  omega

theorem fourth (g : Avoids G S k) (p : 3000 ≤ k) (h : #S ≤ 3*k) :
    #(edges G S) ≤ target (#S) k + 3 := by
  by_contra! a
  obtain ⟨z,F,d,t,l,b⟩ := reduce (r:=3) g p h (by omega)
  have := rank_four d ⟨t.active,t.size.ge⟩ l (H:=F) (fun _ j => j.sub)
  omega

theorem bounds (g : Avoids G S k) (p : 3000 ≤ k) (h : #S ≤ 3*k) :
    #(edges G S) ≤ target (#S) k +
      (if #S ≤ 2*k then 0 else if 2*#S < 5*k then 1 else if #S+1 < 3*k then 2 else 3) := by
  split_ifs with a b c
  · exact first g p a
  · exact second g p b
  · exact third g p c
  · exact fourth g p h

#print axioms rank_four
#print axioms rank_five
#print axioms rank_six
#print axioms fourth
#print axioms bounds
end Bounds614.Cycles
