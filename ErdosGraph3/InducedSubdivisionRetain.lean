import ErdosGraph3.InducedSubdivisionVertices
import ErdosGraph3.InducedSubdivisionEdges

/-!
# The subgraph spanned by selected paths

When both endpoints of each active path are retained, the edge count
is exactly the sum of the path lengths.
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

def Ends (A : Finset B) (P : Finset E) :=
  ∀ e ∈ P, D.src e ∈ A ∧ D.dst e ∈ A

lemma point_mem (h : Ends D A P) (b : e ∈ P) (l : i ≤ D.span e) :
    point D e i ∈ vertices D A P := by
  by_cases v : i = 0
  · rw [v,start,mem_left]
    exact (h e b).1
  by_cases w : i = D.span e
  · rw [w,finish,mem_left]
    exact (h e b).2
  rw [inside D (by omega : 0 < i) (by omega : i < D.span e),mem_right]
  exact ⟨b,by omega,by omega⟩

lemma as_pair {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {x y : V} (a : x ∈ S) (b : y ∈ S) (v : G.Adj x y) :
    ({x,y} : Finset V) ∈ edges G S := by
  obtain ⟨s,i,w⟩ : ∃ s ∈ edges G S, ∀ t, t ∈ s ↔ t = x ∨ t = y :=
    ⟨_,to_pair a b v,by simp⟩
  rwa [show ({x,y} : Finset V) = s by ext t; simp [w]]

theorem retained (h : Ends D A P) : edges (graph D) (vertices D A P) = arcs D P := by
  ext a
  constructor
  · intro u
    obtain ⟨e,i,l,rfl⟩ := graph_arc D u
    obtain ⟨j,_,_,v⟩ := arc_internal D l
    have b := (mem_right D).mp (edge_subset u v)
    exact (mem_arcs D).mpr ⟨e,b.1,i,l,rfl⟩
  intro u
  obtain ⟨e,b,i,l,rfl⟩ := (mem_arcs D).mp u
  exact as_pair (point_mem D h b l.le) (point_mem D h b l) (graph_step D i l)

theorem balance (h : Ends D A P) :
    #(edges (graph D) (vertices D A P)) = total D P := by
  rw [retained D h,size_arcs]
  rfl

#print axioms point_mem
#print axioms retained
#print axioms balance
end Bounds614.Subdivision
