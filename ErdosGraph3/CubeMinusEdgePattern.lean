import ErdosGraph3.SquaresSum

/-!
# A cube with one edge removed

Vertex 0 sees 2,3,4 and vertex 1 sees 5,6,7.
The cross edges form the path 2,5,3,6,4,7. Restoring
the edge 2,7 gives the cube. The two specified vertices
need not be adjacent in the host.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

def cutCube : SimpleGraph (Fin 8) :=
  edge 0 2 ⊔ edge 0 3 ⊔ edge 0 4 ⊔ edge 1 5 ⊔ edge 1 6 ⊔ edge 1 7 ⊔
    edge 2 5 ⊔ edge 3 5 ⊔ edge 3 6 ⊔ edge 4 6 ⊔ edge 4 7

lemma cut_size : cutCube.edgeSet.ncard = 11 := by
  let E : Finset (Sym2 (Fin 8)) :=
    {s(0,2),s(0,3),s(0,4),s(1,5),s(1,6),s(1,7),s(2,5),s(3,5),s(3,6),s(4,6),s(4,7)}
  have h : cutCube.edgeSet = (E : Set (Sym2 (Fin 8))) := by
    simp only [cutCube,edgeSet_sup]
    repeat rw [edgeSet_edge_of_ne (by decide)]
    ext e
    simp only [Set.mem_union,Set.mem_singleton_iff,mem_coe,E,mem_insert,mem_singleton]
    tauto
  rw [h,Set.ncard_coe_finset]
  decide

set_option maxHeartbeats 450000 in
theorem copy
    (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (xu : x ≠ u) (xv : x ≠ v) (xw : x ≠ w) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (xy : x ≠ y) (av : a ≠ v) (aw : a ≠ w) (bw : b ≠ w) (cu : c ≠ u)
    (xa : G.Adj x a) (xb : G.Adj x b) (xc : G.Adj x c)
    (yu : G.Adj y u) (yv : G.Adj y v) (yw : G.Adj y w)
    (au : G.Adj a u) (bu : G.Adj b u) (bv : G.Adj b v)
    (cv : G.Adj c v) (cw : G.Adj c w) :
    cutCube ⊑ G := by
  let f : Fin 8 → V := ![x,y,a,b,c,u,v,w]
  have inj : Function.Injective f := by
    have xa' := xa.ne
    have xb' := xb.ne
    have xc' := xc.ne
    have yu' := yu.ne
    have yv' := yv.ne
    have yw' := yw.ne
    have au' := au.ne
    have bu' := bu.ne
    have bv' := bv.ne
    have cv' := cv.ne
    have cw' := cw.ne
    intro m n
    fin_cases m <;> fin_cases n <;> simp [f] <;> grind
  refine isContained_iff_exists_le_comap.mpr ⟨⟨f,inj⟩,?_⟩
  simp only [cutCube,sup_le_iff,edge_le_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨.inr xa,.inr xb⟩,.inr xc⟩,.inr yu⟩,.inr yv⟩,.inr yw⟩,.inr au⟩,.inr bu⟩,.inr bv⟩,.inr cv⟩,.inr cw⟩

#print axioms cut_size
#print axioms copy
end Bounds766.EdgeCube
