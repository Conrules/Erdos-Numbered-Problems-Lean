import ErdosGraph3.StarDefectEndpoints

/-!
# Two forced neighbours of an opposite pair

For a path through i and its opposite j, the paths through
(i,p i) and (s i,i) must be adjacent to it at their middle
vertices. The opposite endpoint gives two more forced neighbours
by symmetry.
-/

noncomputable section
namespace Bounds552.Defect
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {x y z w a b : V}

namespace Pairing
variable (h : Pairing G)

variable {i j k l : L G x}

variable [Fintype (L G x)] (sz : Fintype.card (L G x) = 6)

include sz in
lemma forward (o : h.Opp i j) (u : h.Through i j w) :
    ∃ z, G.Adj w z ∧ h.Through i (h.p i) z := by
  obtain ⟨z,a,b⟩ := h.both u.1.symm
  have d := h.distant u o
  have r := h.outward o u a (.inl b)
  obtain ⟨k,v⟩ := h.endpoint d a b
  have e : k ≠ j := by
    rintro rfl
    exact a.ne (h.unique u v)
  rcases h.options sz o v r e with f|f
  · exact ⟨z,a,f.symm ▸ v⟩
  have g := v.2
  rw [← f] at g
  have y := h.thin (h.remote d (h.s i)).2 a g u.1.symm (h.swap (h.negative i).symm)
  exact (b.ne y.symm).elim

include sz in
lemma backward (o : h.Opp i j) (u : h.Through i j w) :
    ∃ z, G.Adj w z ∧ h.Through (h.s i) i z := by
  obtain ⟨z,a,b⟩ := h.cross u.1.symm
  have d := h.distant u o
  have r := h.outward o u a (.inr b)
  obtain ⟨k,v⟩ := h.endpoint (h.flip_away d) (h.move a) (i := i) (h.swap b.symm).symm
  have e : k ≠ j := by
    rintro rfl
    exact h.loose z (by rw [← h.unique u v]; exact a.symm)
  rcases h.options sz o v (h.flip_away r) e with f|f
  · have g := (h.reverse v).1
    rw [← f,h.invol z] at g
    have y := h.thin (h.remote d (h.p i)).1 a g u.1.symm (h.positive i).symm
    subst z
    exact (h.loose _ b.symm).elim
  refine ⟨z,a,?_⟩
  have t := h.reverse v
  rwa [← f,h.invol z] at t
end Pairing
#print axioms Pairing.forward
#print axioms Pairing.backward
end Bounds552.Defect
