import ErdosGraph3.StarCubicPropagate

/-!
# A diagonal on two links must itself be a defect edge

If a-c is outside the matching, consecutive links a-b-c-d
force b-d into the matching. The same argument applies in
the reverse direction from c-b-a. Thus d must also be linked
to a, contradicting the common neighbour already found.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}

namespace Frame
variable (h : Frame G m)

include h

lemma crossed (i : Link G a b) (j : Link G b c) (k : Link G c d)
    (n : b ≠ d) (p : G.Adj a c) (r : ¬ (gap G).Adj a c) :
    h.t b = d := by
  have u := h.step i j k n p
  refine h.single _ _ u ?_
  by_contra z
  have f := h.force i j k n p r
  have g := h.force k.symm j.symm i.symm p.ne.symm u.symm (fun s => z s.symm)
  have w : a ≠ d := fun e => i.symm.2 (e.symm ▸ u)
  have q := h.thin w (h.edge a) f.symm g.symm (h.edge d)
  exact w (Function.Involutive.injective h.inv q)

lemma diagonal (i : Link G a b) (j : Link G b c) (p : G.Adj a c) :
    (gap G).Adj a c := by
  by_contra r
  obtain ⟨d,k,n⟩ := h.next_link j
  obtain ⟨e,l,u⟩ := h.next_link i.symm
  have s := h.crossed i j k n p r
  have t := h.crossed j.symm i.symm l u p.symm (fun z => r z.symm)
  have f := h.force i j k n p r
  rw [← t,s] at l
  exact (gap_iff.mp l.1).2 _ (h.edge a) f.symm

lemma close (i : Link G a b) (j : Link G b c) (p : G.Adj a c) :
    Link G a (h.t b) ∧ Link G c (h.t b) := by
  obtain ⟨d,k,n⟩ := h.next_link j
  obtain ⟨e,l,u⟩ := h.next_link i.symm
  have s := h.step i j k n p
  have t := h.step j.symm i.symm l u p.symm
  exact ⟨(h.single _ _ t (h.diagonal i.symm l t)).symm ▸ l,
    (h.single _ _ s (h.diagonal j k s)).symm ▸ k⟩
end Frame
#print axioms Frame.crossed
#print axioms Frame.diagonal
#print axioms Frame.close
end Bounds552.Cubic
