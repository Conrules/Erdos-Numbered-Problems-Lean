import ErdosGraph3.LopsidedExistence
import ErdosGraph3.GapLocalCliques

/-!
# Counting opposite-colour neighbours

Take one copy of each block per colour. The opposite event on
the current block is counted only once, even though all the
variables it uses coincide.
-/

noncomputable section
namespace RamseyGaps.Lopsided
open Finset Real
open scoped Classical

variable {V : Type} {S T U X Y : Finset V} {A B : Event V}
  {F G H : Finset (Event V)} {b d k n r : ℕ} {p q : ℝ}

variable {D : Finset (Finset V)}

def both (D : Finset (Finset V)) : Finset (Event V) := D ×ˢ univ

lemma neighbour (j : G ⊆ both D) (sub : ∀ X ∈ D, X ⊆ S) (A : Event V) :
    G \ far G A ⊆
      (insert A.1 (A.1.biUnion fun x => (Local.active D S x).erase A.1)).image
        (fun X => (X,!A.2)) := by
  intro B h
  obtain ⟨i,l⟩ := mem_sdiff.mp h
  have g := (mem_product.mp (j i)).1
  have v : ¬(A.2 = B.2 ∨ Disjoint A.1 B.1) := fun e => l (mem_filter.mpr ⟨i,e⟩)
  obtain ⟨w,u⟩ := not_or.mp v
  obtain ⟨x,a,c⟩ := not_disjoint_iff.mp u
  have z : (!A.2) = B.2 := by
    revert w
    cases A.2 <;> cases B.2 <;> decide
  refine mem_image.mpr ⟨B.1,?_,by rw [z]⟩
  by_cases e : B.1 = A.1
  · exact mem_insert.mpr (.inl e)
  exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨x,a,
    mem_erase.mpr ⟨e,mem_filter.mpr ⟨g,c,sub B.1 g⟩⟩⟩))

theorem regular (h : Local.System D b d) (sub : ∀ X ∈ D, X ⊆ S) :
    Regular S (both D) (b+1) ((b+1)*(d-1)+1) := by
  refine ⟨fun A i => sub _ (mem_product.mp i).1,fun A i => h.size _ (mem_product.mp i).1,?_⟩
  intro A i G j
  have m := (mem_product.mp i).1
  have d' : ∀ x ∈ A.1, #((Local.active D S x).erase A.1) ≤ d-1 := by
    intro x u
    have e : A.1 ∈ Local.active D S x := mem_filter.mpr ⟨m,u,sub _ m⟩
    rw [card_erase_of_mem e]
    exact Nat.sub_le_sub_right (h.degree S x) 1
  rw [← card_sdiff_of_subset (show far G A ⊆ G from filter_subset _ _)]
  refine (card_le_card (neighbour j sub A)).trans
    (card_image_le.trans ((card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)))
  refine card_biUnion_le.trans ((sum_le_sum d').trans ?_)
  rw [sum_const,h.size _ m,smul_eq_mul]

#print axioms neighbour
#print axioms regular
end RamseyGaps.Lopsided
