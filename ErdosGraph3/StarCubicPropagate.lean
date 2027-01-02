import ErdosGraph3.StarCubicFrame

/-!
# Propagation along the two remaining defect edges

For links a-b-c, an edge from a to c propagates to the
next diagonal b-d. If a-c is outside the defect matching,
the mate of a must be adjacent to d.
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

lemma next_link (a : Link G x y) : ∃ z, Link G y z ∧ x ≠ z := by
  have w : #((rest G y).erase x) = 1 := by
    rw [card_erase_of_mem (link_iff.mpr a.symm),h.links]
  obtain ⟨z,i⟩ := card_pos.mp (show 0 < #((rest G y).erase x) by omega)
  exact ⟨z,link_iff.mp (mem_erase.mp i).2,(mem_erase.mp i).1.symm⟩

lemma next_eq (i : Link G x y) (j : Link G y z) (n : x ≠ z)
    (u : Link G y a) (f : x ≠ a) : z = a := by
  have w : #((rest G y).erase x) = 1 := by
    rw [card_erase_of_mem (link_iff.mpr i.symm),h.links]
  exact card_le_one_iff.mp w.le (mem_erase.mpr ⟨n.symm,link_iff.mpr j⟩)
    (mem_erase.mpr ⟨f.symm,link_iff.mpr u⟩)

lemma step (i : Link G a b) (j : Link G b c) (k : Link G c d)
    (n : b ≠ d) (p : G.Adj a c) : G.Adj b d := by
  obtain ⟨z,f,g⟩ := h.toNear.switch p.symm i.1
  have u : Link G c z := ⟨f,(gap_iff.mp j.1).2 z g⟩
  rwa [h.next_eq j u g.ne k n] at g

lemma force (i : Link G a b) (j : Link G b c) (k : Link G c d)
    (n : b ≠ d) (p : G.Adj a c) (r : ¬ (gap G).Adj a c) :
    G.Adj (h.t a) d := by
  obtain ⟨z,f,g⟩ := h.toNear.switch p.symm (h.defect a)
  have u : Link G c z := by
    refine ⟨f,fun e => ?_⟩
    have w : h.t a ≠ c := fun v => r (v ▸ h.defect a)
    have v := h.thin w g e (h.edge a).symm p.symm
    exact r (v ▸ f.symm)
  have w : b ≠ z := by
    intro e
    subst z
    exact (gap_iff.mp i.1).2 _ (h.edge a) g.symm
  rwa [h.next_eq j u w k n] at g
end Frame
#print axioms Frame.step
#print axioms Frame.force
end Bounds552.Cubic
