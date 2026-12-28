import ErdosGraph3.CubeRigidArcs

/-!
# The local graph is a cyclic tripartition

When there are at most 3d vertices and every outdegree is at
least d, all in- and outdegrees are exactly d. At any fixed
vertex i, incoming, outgoing and unrelated vertices form three
equal classes. Their outgoing sets cycle between the classes.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Rigid

variable {V : Type*} {W : Finset V} {D : V → Finset V} {d : ℕ} {i j k : V}

def rest (W A B : Finset V) := W \ (A ∪ B)

@[simp] theorem mem_rest {A B : Finset V} :
    i ∈ rest W A B ↔ i ∈ W ∧ i ∉ A ∧ i ∉ B := by
  simp only [rest,mem_sdiff,mem_union,not_or]

theorem complement {A B C : Finset V} (s : W.card ≤ 3*d)
    (a : A ⊆ W) (b : B ⊆ W) (c : C ⊆ W) (u : A.card = d)
    (v : B.card = d) (w : C.card = d)
    (e : Disjoint A B) (f : Disjoint A C) (g : Disjoint B C) :
    C = rest W A B := by
  apply eq_of_subset_of_card_le
  · exact fun _ t => mem_rest.mpr ⟨c t,disjoint_left.mp f.symm t,disjoint_left.mp g.symm t⟩
  rw [rest,card_sdiff_of_subset (union_subset a b),card_union_of_disjoint e,u,v,w]
  omega

namespace System
variable (h : System W D d) (s : W.card ≤ 3*d)
include h s

theorem prior (hi : i ∈ W) (a : j ∈ D i) : D j = incoming W D i := by
  have hj := h.inside i hi a
  obtain ⟨l,r⟩ := h.balanced s
  have v := complement s (h.inside i hi) (show incoming W D j ⊆ W from filter_subset _ _)
    (h.inside j hj) (l i hi) (r j hj) (l j hj) (h.missTarget hi a) (h.separate i hi j a)
    (h.noBack hj).symm
  exact v.trans (complement s (h.inside i hi) (filter_subset _ _) (filter_subset _ _)
    (l i hi) (r j hj) (r i hi) (h.missTarget hi a) (h.noBack hi)
    (h.missSource hi a).symm).symm

theorem source (hi : i ∈ W) (a : j ∈ D i) : D i = rest W (D j) (incoming W D j) := by
  have hj := h.inside i hi a
  obtain ⟨l,r⟩ := h.balanced s
  exact complement s (h.inside j hj) (filter_subset _ _) (h.inside i hi)
    (l j hj) (r j hj) (l i hi) (h.noBack hj) (h.separate i hi j a).symm
    (h.missTarget hi a).symm

theorem next (hi : i ∈ W) (a : j ∈ D i) :
    incoming W D j = rest W (D i) (incoming W D i) := by
  have hj := h.inside i hi a
  obtain ⟨l,r⟩ := h.balanced s
  exact complement s (h.inside i hi) (filter_subset _ _) (filter_subset _ _)
    (l i hi) (r i hi) (r j hj) (h.noBack hi) (h.missTarget hi a) (h.missSource hi a)

theorem unrelated (hi : i ∈ W) (hj : j ∈ rest W (D i) (incoming W D i)) (p : 0 < d) :
    D j = D i := by
  obtain ⟨k,hk⟩ := card_pos.mp (p.trans_le (h.size i hi))
  have e : j ∈ incoming W D k := by rw [h.next s hi hk]; exact hj
  obtain ⟨v,u⟩ := mem_in.mp e
  exact (h.source s v u).trans (h.source s hi hk).symm

theorem size_eq (hi : i ∈ W) (p : 0 < d) : W.card = 3*d := by
  obtain ⟨j,a⟩ := card_pos.mp (p.trans_le (h.size i hi))
  have hj := h.inside i hi a
  obtain ⟨l,r⟩ := h.balanced s
  have e := h.three hi a
  rw [l i hi,l j hj,r j hj] at e
  omega

end System

end Rigid

#print axioms Rigid.System.prior
#print axioms Rigid.System.source
#print axioms Rigid.System.next
#print axioms Rigid.System.unrelated
#print axioms Rigid.System.size_eq
end Bounds86
