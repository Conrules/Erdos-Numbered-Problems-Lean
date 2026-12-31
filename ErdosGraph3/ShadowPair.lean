import ErdosGraph3.ShadowMate

/-!
# Two link edges and two connecting edges

If the second endpoints of the connecting edges differ,
linearity ensures that all four triples are distinct.
-/

noncomputable section
namespace Bounds1178
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)}
  {e f g j S : Finset V} {x y z u v w i a b c d : V} {n : ℕ}

structure Pairs (H : Finset (Finset V)) (i x y u v : V) : Prop where
  left : Tr H i x y
  right : Tr H i u v
  sep : Separate x y u v

lemma pairs (k : Linear H) (p : Tr H i x y) (q : Tr H i u v) (a : x ≠ u)
    (b : x ≠ v) : Pairs H i x y u v := by
  refine ⟨p,q,p.yz,a,b,?_,?_,q.yz⟩
  · rintro rfl
    exact b (p.turn.unique q k)
  · rintro rfl
    exact a (p.turn.unique q.turn k)

lemma Pairs.flip (t : Pairs H i x y u v) : Pairs H i x y v u := by
  obtain ⟨a,b,c,d,e,f⟩ := t.sep
  exact ⟨t.left,t.right.turn,a,c,b,e,d,f.symm⟩

lemma Pairs.rev (t : Pairs H i x y u v) : Pairs H i u v x y := by
  obtain ⟨a,b,c,d,e,f⟩ := t.sep
  exact ⟨t.right,t.left,f,b.symm,d.symm,c.symm,e.symm,a⟩

lemma diff {a b c x : V} (h : x ∈ e) (p : x ≠ a) (q : x ≠ b) (r : x ≠ c) :
    ({a,b,c} : Finset V) ≠ e := by
  rintro rfl
  simp [p,q,r] at h

lemma Pairs.distinct (t : Pairs H i x y u v) (k : Linear H)
    (p : Tr H x u w) (_q : Tr H b v z) (h : b = x ∨ b = y) :
    Separate ({i,x,y} : Finset V) {i,u,v} {x,u,w} {b,v,z} := by
  obtain ⟨_,xu,xv,yu,yv,uv⟩ := t.sep
  have vw : v ≠ w := by
    rintro rfl
    exact t.left.xy (t.right.swap.turn.unique p.swap.turn k)
  refine ⟨diff (x := u) (by simp) t.right.xy.symm xu.symm yu.symm,
    diff (x := u) (by simp) t.right.xy.symm xu.symm yu.symm,
    diff (x := v) (by simp) t.right.xz.symm xv.symm yv.symm,
    diff (x := x) (by simp) t.left.xy.symm xu xv,?_,
    diff (x := v) (by simp) xv.symm uv.symm vw⟩
  rcases h with rfl | rfl
  · exact diff (x := b) (by simp) t.left.xy.symm xu xv
  · exact diff (x := b) (by simp) t.left.xz.symm yu yv

#print axioms pairs
#print axioms Pairs.distinct
end Bounds1178
