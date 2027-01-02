import ErdosGraph3.InducedSubdivisionArc

/-!
# All edges of the subdivision

Edges on different paths cannot coincide, even when their endpoints in the
underlying network coincide.
-/

noncomputable section
namespace Bounds614.Subdivision
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (edges edge_rep edge_subset star_card pair_mem to_pair)
open Sum (inl inr)
open Assembly (Supported Exterior Witness)
variable {B E : Type} {A : Finset B} {P Q : Finset E}
  {S T Y : Finset (B ⊕ E × ℕ)} {e f : E} {x y z : B}
  {k n m d p q r t i j : ℕ}

variable (D : Network B E)

def arcs (P : Finset E) := P.biUnion fun e => (range (D.span e)).image (arc D e)

lemma mem_arcs {a : Finset (B ⊕ E × ℕ)} : a ∈ arcs D P ↔
    ∃ e ∈ P, ∃ i < D.span e, arc D e i = a := by simp [arcs]

lemma size_arcs (P : Finset E) : #(arcs D P) = ∑ e ∈ P, D.span e := by
  unfold arcs
  rw [card_biUnion]
  · exact sum_congr rfl fun e _ => (card_image_of_injective _ (arc_injective D e)).trans
      (card_range _)
  intro e _ f _ v
  apply Finset.disjoint_left.mpr
  intro a u w
  obtain ⟨i,b,rfl⟩ := mem_image.mp u
  obtain ⟨j,_,t⟩ := mem_image.mp w
  exact v (arc_path D (mem_range.mp b) t.symm).symm

def graph : SimpleGraph (B ⊕ E × ℕ) where
  Adj x y := x ≠ y ∧ ∃ e i, i < D.span e ∧ arc D e i = {x,y}
  symm := ⟨by
    rintro x y ⟨v,e,i,b,t⟩
    exact ⟨v.symm,e,i,b,t.trans (pair_comm _ _)⟩⟩
  loopless := ⟨by intro x m; exact m.1 rfl⟩

lemma graph_step (i : ℕ) (h : i < D.span e) :
    (graph D).Adj (point D e i) (point D e (i+1)) :=
  ⟨step D e i,e,i,h,rfl⟩

lemma graph_arc {a : Finset (B ⊕ E × ℕ)} (v : a ∈ edges (graph D) S) :
    ∃ e i, i < D.span e ∧ arc D e i = a := by
  obtain ⟨x,_,y,_,j,rfl⟩ := edge_rep v
  obtain ⟨e,i,u,h⟩ := j.2
  refine ⟨e,i,u,h.trans ?_⟩
  ext t
  simp only [mem_insert,mem_singleton]

#print axioms size_arcs
#print axioms graph_step
#print axioms graph_arc
end Bounds614.Subdivision
