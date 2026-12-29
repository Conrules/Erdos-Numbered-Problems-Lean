import ErdosGraph3.SparseRankTight

/-!
# The obstruction hypergraph has no Berge triangles

Two distinct minimal tight families intersect in at most one
edge. If a third one joined their exclusive parts, it would be
contained in their union and would have at most two edges.
Nonintegrality rules this out.
-/

noncomputable section
namespace Bounds766.Rank
open Finset Bounds766.Occupancy
open scoped Classical

variable {V : Type*} {a b r k n m d s t : ℕ} {A B U S P Q : Finset (Finset V)}
  {e f g : Finset V}

def atoms (a b r k : ℕ) (U : Finset (Finset V)) := U.powerset.filter (Atom a b r k)

@[simp] lemma mem_atoms : A ∈ atoms a b r k U ↔ A ⊆ U ∧ Atom a b r k A := by
  simp [atoms]

lemma Atom.other (p : Mild a b r (3*k) U) (s : Atom a b r k A)
    (t : Atom a b r k B) (m : A ⊆ U) (n : B ⊆ U) (ne : A ≠ B) (x : e ∈ A)
    (y : e ∈ B) (z : f ∈ A) (d : f ≠ e) : f ∉ B := by
  intro h
  exact d (card_le_one.mp (s.distinct p t m n ne)
    f (mem_inter.mpr ⟨z,h⟩) e (mem_inter.mpr ⟨x,y⟩))

theorem Mild.separate (p : Mild a b r (3*k) U) (d : ¬a ∣ b)
    (s : Atom a b r k A) (t : Atom a b r k B) (h : Atom a b r k S)
    (m : A ⊆ U) (n : B ⊆ U) (j : S ⊆ U)
    (ne : A ≠ B) (x : e ∈ A) (y : e ∈ B) (z : f ∈ A) (w : g ∈ B)
    (u : f ≠ e) (v : g ≠ e) (c : f ∈ S) : g ∉ S := by
  intro q
  have a₁ := s.other p t m n ne x y z u
  have b₁ := t.other p s n m ne.symm y x w v
  have f₁ : S ≠ A := fun l => b₁ (l ▸ q)
  have f₂ : S ≠ B := fun l => a₁ (l ▸ c)
  have o : order (A ∪ B) ≤ 2*k :=
    (order_union ..).trans (by have := s.small; have := t.small; omega)
  have l := p.close s.tight t.tight m n ⟨_,mem_inter.mpr ⟨x,y⟩⟩ (o.trans (by omega))
  have r₁ : 2 ≤ #(S ∩ (A ∪ B)) := by
    have sub : ({f,g} : Finset (Finset V)) ⊆ S ∩ (A ∪ B) := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_inter.mpr ⟨c,mem_union_left _ z⟩,mem_inter.mpr ⟨q,mem_union_right _ w⟩⟩
    exact (card_pair (ne_of_mem_of_not_mem z b₁)).symm.le.trans (card_le_card sub)
  have r₂ := h.inter p j (union_subset m n) l.1 o r₁
  have split : S ⊆ (S ∩ A) ∪ (S ∩ B) := by
    intro F mF
    rcases mem_union.mp (r₂ mF) with a|b
    · exact mem_union_left _ (mem_inter.mpr ⟨mF,a⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mF,b⟩)
  have upper := (card_le_card split).trans ((card_union_le ..).trans (Nat.add_le_add
    (h.distinct p s j m f₁) (h.distinct p t j n f₂)))
  have low := h.tight.nonintegral h.many d
  omega

theorem Mild.sparse (p : Mild a b r (3*k) U) (d : ¬a ∣ b)
    (fit : ∀ A ∈ atoms a b r k U, #A ≤ m) : Sparse U (atoms a b r k U) m := by
  refine ⟨fun _ u => (mem_atoms.mp u).1,fun A u =>
    ⟨(mem_atoms.mp u).2.many,fit A u⟩,?_⟩
  intro e A B x y ne f z u g w v S l c
  obtain ⟨m,t⟩ := mem_link.mp x
  obtain ⟨n,r⟩ := mem_link.mp y
  obtain ⟨i,s⟩ := mem_atoms.mp m
  obtain ⟨j,q⟩ := mem_atoms.mp n
  obtain ⟨b,h⟩ := mem_atoms.mp l
  exact p.separate d s q h i j b ne t r z w u v c

#print axioms Atom.other
#print axioms Mild.separate
#print axioms Mild.sparse
end Bounds766.Rank
