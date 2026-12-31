import ErdosGraph3.CubeMinusEdgePattern

/-!
# A complete two-by-three block in the link

Let a,b be neighbours of x, and let z,u,v be neighbours
of y. If every edge of the two-by-three rectangle is present
then each of its last three vertices has at most five common
neighbours with x. An additional one gives the required path.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

structure Block (G : SimpleGraph V) (x y z a b u v : V) : Prop where
  xy : x ≠ y
  ya : y ≠ a
  yb : y ≠ b
  ab : a ≠ b
  xz : x ≠ z
  xu : x ≠ u
  xv : x ≠ v
  zu : z ≠ u
  zv : z ≠ v
  uv : u ≠ v
  xa : G.Adj x a
  xb : G.Adj x b
  yz : G.Adj y z
  yu : G.Adj y u
  yv : G.Adj y v
  az : G.Adj a z
  au : G.Adj a u
  av : G.Adj a v
  bz : G.Adj b z
  bu : G.Adj b u
  bv : G.Adj b v

lemma Block.exchange (h : Block G x y z a b u v) : Block G x y z a b v u :=
  ⟨h.xy,h.ya,h.yb,h.ab,h.xz,h.xv,h.xu,h.zv,h.zu,h.uv.symm,h.xa,h.xb,h.yz,
    h.yv,h.yu,h.az,h.av,h.au,h.bz,h.bv,h.bu⟩

lemma Block.extend (h : Block G x y z a b u v) (xw : G.Adj x w) (wz : G.Adj w z)
    (out : w ∉ ({y,a,b,u,v} : Finset V)) : cutCube ⊑ G := by
  have an := h.av.ne
  have bn := h.bz.ne
  obtain ⟨xy,ya,yb,ab,xz,xu,xv,zu,zv,uv,xa,xb,yz,yu,yv,az,au,_,_,bu,bv⟩ := h
  simp only [mem_insert,mem_singleton,not_or] at out
  refine copy (x := x) (y := y) (a := w) (b := a) (c := b) (u := z) (v := u) (w := v)
    ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_
    xw xa xb yz yu yv
    wz az au bu bv <;> grind

lemma Block.five [Fintype V] (h : Block G x y z a b u v) (no : ¬cutCube ⊑ G) :
    #(joint G x z) ≤ 5 := by
  by_contra! t
  obtain ⟨w,r,p⟩ := exists_mem_notMem_of_card_lt_card
    (show #({y,a,b,u,v} : Finset V) < #(joint G x z) from card_le_five.trans_lt t)
  exact no (h.extend (mem_joint.mp r).1 (mem_joint.mp r).2.symm p)

#print axioms Block.extend
#print axioms Block.five
end Bounds766.EdgeCube
