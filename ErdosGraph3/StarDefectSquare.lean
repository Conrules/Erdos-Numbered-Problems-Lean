import ErdosGraph3.StarDefectForced

/-!
# Excluding the six-regular case without a search

If i,j are opposite in the link, consider the four paths
with endpoints indexed by (i,j), (p j,s i), (s i,i) and
(p j,j). Their middle vertices give a forbidden four-cycle.
In particular a six-regular graph on 32 vertices contains
a four-cycle.
-/

noncomputable section
namespace Bounds552.Defect
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {x y z w a b : V}

namespace Pairing
variable (h : Pairing G)

variable {i j k l : L G x}

lemma different (u : h.Through i j z) (v : h.Through k l w) (n : i ≠ k) :
    z ≠ w := by
  rintro rfl
  exact n (Subtype.ext (h.thin (h.off u) i.2 u.1.symm k.2 v.1.symm))

variable [Fintype (L G x)] (sz : Fintype.card (L G x) = 6)

include sz in
lemma left (o : h.Opp i j) (u : h.Through i j w) :
    ∃ z, G.Adj w z ∧ h.Through (h.p j) j z := by
  obtain ⟨z,a,b⟩ := h.forward sz (h.other o) (h.reverse u)
  exact ⟨h.t z,(h.swap a.symm).symm,h.reverse b⟩

include sz in
lemma right (o : h.Opp i j) (u : h.Through i j w) :
    ∃ z, G.Adj w z ∧ h.Through j (h.s j) z := by
  obtain ⟨z,a,b⟩ := h.backward sz (h.other o) (h.reverse u)
  exact ⟨h.t z,(h.swap a.symm).symm,h.reverse b⟩

include sz in
lemma impossible (o : h.Opp i j) : False := by
  have r := h.rotate sz o
  obtain ⟨a,u⟩ := h.through o.ne
  obtain ⟨b,v⟩ := h.through r.ne
  obtain ⟨c,ac,k⟩ := h.backward sz o u
  obtain ⟨d,ad,t⟩ := h.left sz o u
  obtain ⟨e,be,w⟩ := h.right sz r v
  obtain ⟨f,bf,y⟩ := h.forward sz r v
  rw [h.ss] at w
  rw [h.pp] at y
  have ec := h.unique w k
  have fd := h.unique y t
  subst e
  subst f
  exact h.different k t r.ne.symm (h.thin (h.different u v (h.other o).pos.symm)
    ac be ad bf)
end Pairing

section
variable [Fintype V] [DecidableRel G.Adj]

theorem no_five (h : Near G 5 1) : False := by
  obtain ⟨p⟩ := pairing h (by decide)
  have e : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.size]; decide)
  obtain ⟨x⟩ := e
  have s : Fintype.card (L G x) = 6 := size h x
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (L G x) by omega)
  exact p.impossible s (p.far i)

end
#print axioms Pairing.impossible
#print axioms no_five
end Bounds552.Defect
