import ErdosGraph3.LocalDensityFour

/-!
# Four steps in a graph without triangles or four-cycles

Start the comparison of Erdős 159 and 667. A walk that does
not immediately traverse an edge backwards has five distinct
vertices if it has length four and the graph has girth at least five.
-/

noncomputable section
namespace Bounds667.Square
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds552 (Thin thin_of_no_cycle)
open Bounds544.Shearer (deg)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w u : V} {n N m k p q r t a b d i j : ℕ}

def NoTri (G : SimpleGraph V) :=
  ∀ ⦃x y z : V⦄, G.Adj x y → G.Adj y z → G.Adj x z → False

lemma walk (h : Thin G) (g : NoTri G)
    (i : x ∈ S) (j : y ∈ S) (k : z ∈ S) (l : w ∈ S) (m : u ∈ S)
    (a : G.Adj x y) (b : G.Adj y z) (c : G.Adj z w) (d : G.Adj w u)
    (e : x ≠ z) (f : y ≠ w) (p : z ≠ u) : 5 ≤ #S := by
  have o : x ≠ w := fun q => g a b (q.symm ▸ c.symm)
  have r : y ≠ u := fun q => g b c (q.symm ▸ d.symm)
  have t : x ≠ u := fun q => f (h e a b.symm (q.symm ▸ d.symm) c)
  have v : ({x,y,z,w,u} : Finset V) ⊆ S :=
    insert_subset i (insert_subset j (insert_subset k (insert_subset l (singleton_subset_iff.mpr m))))
  have q := card_le_card v
  simpa [a.ne,b.ne,c.ne,d.ne,e,f,o,p,r,t] using q

lemma take_step (g : 2 ≤ deg G S x) (y : V) :
    ∃ z ∈ S, G.Adj x z ∧ y ≠ z := by
  by_contra! b
  have t : near G S x ⊆ {y} := by
    intro z i
    obtain ⟨j,e⟩ := mem_near.mp i
    exact mem_singleton.mpr (b z j e).symm
  have a := card_le_card t
  rw [card_singleton] at a
  exact (show 2 ≤ 1 from g.trans a).not_gt (by decide)
#print axioms walk
#print axioms take_step
end Bounds667.Square
