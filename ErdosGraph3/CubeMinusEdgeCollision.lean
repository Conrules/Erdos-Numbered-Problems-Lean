import ErdosGraph3.CubeMinusEdgeBlock

/-!
# Overlapping blocks

For fixed x,z,a,b there are at most three possible choices
of y. Fix one block with last two columns u and v. An
additional choice j outside {y,u,v} supplies a second
column. Whether this column is inside or outside the first
block, a path between two new neighbourhoods results.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

lemma Block.inside (h : Block G x y z a b u v)
    (ja : j ≠ a) (jb : j ≠ b) (jx : j ≠ x) (jy : j ≠ y) (jv : j ≠ v)
    (jz : G.Adj j z) (ju : G.Adj j u) : cutCube ⊑ G := by
  have an := h.az.ne
  have bn := h.bu.ne
  obtain ⟨xy,ya,yb,ab,xz,xu,xv,zu,zv,uv,xa,xb,yz,yu,yv,_,au,av,bz,_,bv⟩ := h
  refine copy (x := z) (y := a) (a := j) (b := y) (c := b) (u := u) (v := v) (w := x)
    ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_
    jz.symm yz.symm bz.symm au av xa.symm
    ju yu yv bv xb.symm <;> grind

lemma Block.outside (h : Block G x y z a b u v)
    (ja : j ≠ a) (jb : j ≠ b) (jy : j ≠ y) (ju : j ≠ u) (jv : j ≠ v)
    (rz : r ≠ z) (ru : r ≠ u) (rv : r ≠ v) (ry : r ≠ y)
    (jz : G.Adj j z) (jr : G.Adj j r) (ar : G.Adj a r) (br : G.Adj b r) :
    cutCube ⊑ G := by
  have an := h.az.ne
  have bn := h.bv.ne
  obtain ⟨_,ya,yb,ab,_,_,_,zu,zv,uv,_,_,yz,yu,yv,_,au,av,bz,bu,_⟩ := h
  refine copy (x := z) (y := a) (a := j) (b := b) (c := y) (u := r) (v := u) (w := v)
    ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_
    jz.symm bz.symm yz.symm ar au av
    jr br bu yu yv <;> grind

theorem Block.conflict (h : Block G x y z a b u v) (k : Block G x j z a b p q)
    (out : j ∉ ({y,u,v} : Finset V)) : cutCube ⊑ G := by
  simp only [mem_insert,mem_singleton,not_or] at out
  have l : ∃ r, r ≠ y ∧ r ≠ z ∧ G.Adj j r ∧ G.Adj a r ∧ G.Adj b r := by
    by_cases e : p = y
    · exact ⟨q,by rw [← e]; exact k.uv.symm,k.zv.symm,k.yv,k.av,k.bv⟩
    exact ⟨p,e,k.zu.symm,k.yu,k.au,k.bu⟩
  obtain ⟨r,ry,rz,jr,ar,br⟩ := l
  by_cases ru : r = u
  · subst r
    exact h.inside k.ya k.yb k.xy.symm out.1 out.2.2 k.yz jr
  by_cases rv : r = v
  · subst r
    exact h.exchange.inside k.ya k.yb k.xy.symm out.1 out.2.1 k.yz jr
  exact h.outside k.ya k.yb out.1 out.2.1 out.2.2 rz ru rv ry k.yz jr ar br

#print axioms Block.inside
#print axioms Block.outside
#print axioms Block.conflict
end Bounds766.EdgeCube
