import ErdosGraph3.OverlapLinear

/-!
# Separating high-degree vertices by a large red codegree

For the H₅ branch of Erdős 567. If two red vertices x and z have
three or more common neighbours, those neighbours are independent.
A vertex in the neighbourhood of x other than z meets at most one
of them, even if we count the vertex itself as a conflict.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {B U I S : Finset V} {T A : Finset W} {x z : V} {N D F d : ℕ}

def clash (G : SimpleGraph V) (b i : V) : Prop := b = i ∨ G.Adj b i

lemma common_independent (no : ¬ H5 ⊑ G) (ne : z ≠ x) (many : 3 ≤ #I)
    (ax : ∀ i ∈ I, G.Adj x i) (az : ∀ i ∈ I, G.Adj z i) :
    Bounds112.Independent G.Adj I := by
  intro i hi j hj _ ij
  have book : Book G i j x z := ⟨ij,ne.symm,(ax _ hi).symm,(ax _ hj).symm,
    (az _ hi).symm,(az _ hj).symm⟩
  have sub : I ⊆ {i,j} := fun b hb => by
    simpa only [mem_insert,mem_singleton] using book.rigid no (ax b hb).symm (az b hb).symm
  have e := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_singleton] at e
  omega

lemma common_unique (no : ¬ H5 ⊑ G) (ne : z ≠ x) (many : 3 ≤ #I)
    (ax : ∀ i ∈ I, G.Adj x i) (az : ∀ i ∈ I, G.Adj z i)
    {b : V} (xb : G.Adj x b) (zb : z ≠ b) :
    ∀ i ∈ I, ∀ j ∈ I, clash G b i → clash G b j → i = j := by
  have ind := common_independent no ne many ax az
  intro i hi j hj bi bj
  by_contra diff
  rcases bi with rfl | bi <;> rcases bj with rfl | bj
  · exact diff rfl
  · exact ind _ hi _ hj diff bj
  · exact ind _ hi _ hj diff bi.symm
  have book : Book G x b i j := ⟨xb,diff,ax _ hi,bi,ax _ hj,bj⟩
  exact (book.rigid no (az _ hi) (az _ hj)).elim ne zb

#print axioms common_independent
#print axioms common_unique
end Bounds567.Packing
