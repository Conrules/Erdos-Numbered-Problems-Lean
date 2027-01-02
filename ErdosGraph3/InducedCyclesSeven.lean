import ErdosGraph3.InducedCyclesCross

/-!
# Seven distinct membership patterns

All seven nonzero binary triples must appear among the edge signatures.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

def pattern (J K L : Finset (Finset V)) (s : Set (Finset (Finset V))) : Bool × Bool × Bool :=
  (decide (J ∈ s),decide (K ∈ s),decide (L ∈ s))

lemma Triple.present (a : Triple F J K L) (u : e ∈ F) :
    (decide (e ∈ J),decide (e ∈ K),decide (e ∈ L)) ∈
      (signatures F).image (pattern J K L) := by
  exact mem_image.mpr ⟨sig F e,mem_image_of_mem (sig F) u,by
    simp [pattern,sig,a.a,a.b,a.c]⟩

def patterns : Finset (Bool × Bool × Bool) :=
  {(true,true,true), (true,true,false), (false,true,true), (true,false,true),
   (true,false,false), (false,true,false), (false,false,true)}

theorem seven (a : Triple F J K L) (h : Cross F) : 7 ≤ #(signatures F) := by
  have u : #patterns = 7 := by decide
  apply le_trans _ (card_image_le (s:=signatures F) (f:=pattern J K L))
  rw [←u]
  apply card_le_card
  simp only [patterns,insert_subset_iff,singleton_subset_iff]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨e,r,t,v⟩ := h a.a a.b a.c a.abc
    simpa [r,t,v] using a.present (a.a.sub r)
  · obtain ⟨e,r,t,v⟩ := a.pair h
    simpa [r,t,v] using a.present (a.a.sub r)
  · obtain ⟨e,r,t,v⟩ := a.rotate.pair h
    simpa [r,t,v] using a.present (a.b.sub r)
  · obtain ⟨e,r,t,v⟩ := a.rotate.rotate.pair h
    simpa [r,t,v] using a.present (a.c.sub r)
  · obtain ⟨e,r,t,v⟩ := a.one h
    simpa [r,t,v] using a.present (a.a.sub r)
  · obtain ⟨e,r,t,v⟩ := a.rotate.one h
    simpa [r,t,v] using a.present (a.b.sub r)
  · obtain ⟨e,r,t,v⟩ := a.rotate.rotate.one h
    simpa [r,t,v] using a.present (a.c.sub r)

#print axioms Triple.present
#print axioms seven
end Bounds614.Cycles
