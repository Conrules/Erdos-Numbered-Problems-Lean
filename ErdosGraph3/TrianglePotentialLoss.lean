import ErdosGraph3.TrianglePotentialLocal
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Which incident edges disappear?

Delete a closed neighbourhood centred at z. At a surviving
vertex x, the edge xy disappears precisely for choices z
among all neighbours of y other than x.
-/

noncomputable section
namespace Bounds544.Shearer
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T B : Finset V}
  {x y z : V} {k m n d a b : ℕ}

lemma residual (G : SimpleGraph V) (S : Finset V) (x z : V) :
    deg G (near Gᶜ S z) x +
    #((near G S x).filter fun y => ¬Gᶜ.Adj z y) = deg G S x := by
  have e : near G (near Gᶜ S z) x =
      (near G S x).filter (Gᶜ.Adj z) := by
    ext v
    simp only [mem_near,mem_filter]
    exact and_right_comm
  unfold deg
  rw [e,card_filter_add_card_filter_not]

lemma lost_on_edge (h : Limited G S 2) (i : x ∈ S) (j : y ∈ near G S x) :
    ((near Gᶜ S x).filter fun z => ¬Gᶜ.Adj z y) = (near G S y).erase x := by
  ext z
  rw [mem_filter,mem_erase]
  have a := backward i j
  have b := independent h (mem_near.mp j).1
  constructor
  · rintro ⟨l,m⟩
    obtain ⟨t,u⟩ := mem_near.mp l
    have e : z ≠ y := fun k => u.2 (k.symm ▸ (mem_near.mp j).2)
    exact ⟨u.1.symm,mem_near.mpr ⟨t,G.adj_symm (Classical.byContradiction fun p =>
      m ⟨e,p⟩)⟩⟩
  rintro ⟨e,l⟩
  exact ⟨mem_near.mpr ⟨(mem_near.mp l).1,b a l e.symm⟩,fun p =>
    p.2 (mem_near.mp l).2.symm⟩

#print axioms residual
#print axioms lost_on_edge
end Bounds544.Shearer
