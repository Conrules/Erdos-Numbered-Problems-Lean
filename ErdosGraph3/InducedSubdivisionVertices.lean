import ErdosGraph3.InducedSubdivisionPath

/-!
# Counting the retained vertices

For each active path introduce exactly span minus one internal vertices.
The additive form avoids natural-number subtraction in later applications.
-/

noncomputable section
namespace Bounds614.Subdivision
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (edges edge_rep edge_subset star_card pair_mem to_pair)
open Sum (inl inr)
open Assembly (Supported Exterior Witness)
variable {B E : Type} {A : Finset B} {P Q : Finset E}
  {S T Y : Finset (B ⊕ E × ℕ)} {e f : E} {x y z : B}
  {k n m d p q r t i j : ℕ}

variable (D : Network B E)

def middle (P : Finset E) : Finset (E × ℕ) :=
  P.biUnion fun e => (Ico 1 (D.span e)).image (Prod.mk e)

def vertices (A : Finset B) (P : Finset E) := A.disjSum (middle D P)

lemma mem_middle : (e,i) ∈ middle D P ↔ e ∈ P ∧ 0 < i ∧ i < D.span e := by
  simp [middle,Nat.succ_le_iff]

@[simp] lemma mem_left : inl x ∈ vertices D A P ↔ x ∈ A := inl_mem_disjSum

@[simp] lemma mem_right : inr (e,i) ∈ vertices D A P ↔
    e ∈ P ∧ 0 < i ∧ i < D.span e := inr_mem_disjSum.trans (mem_middle D)

lemma size_middle (P : Finset E) : #(middle D P) = ∑ e ∈ P, (D.span e - 1) := by
  unfold middle
  rw [card_biUnion]
  · apply sum_congr rfl
    intro e _
    rw [card_image_of_injective _ (show Function.Injective (Prod.mk e : ℕ → E × ℕ) from
      fun _ _ h => (Prod.mk.inj h).2),Nat.card_Ico]
  intro e _ f _ v
  apply Finset.disjoint_left.mpr
  rintro ⟨g,i⟩ u w
  simp only [mem_image,Prod.mk.injEq] at u w
  obtain ⟨_,_,rfl,_⟩ := u
  obtain ⟨_,_,b,_⟩ := w
  exact v b.symm

def total (P : Finset E) : ℕ := ∑ e ∈ P, D.span e

theorem size_vertices (A : Finset B) (P : Finset E) :
    #(vertices D A P) + #P = #A + total D P := by
  rw [vertices,card_disjSum,size_middle,add_assoc,show #P = ∑ _e ∈ P, 1 from
    card_eq_sum_ones P,←sum_add_distrib]
  unfold total
  exact congrArg (#A + ·) (sum_congr rfl (fun e _ => by have := D.large e; omega))

#print axioms mem_middle
#print axioms size_middle
#print axioms size_vertices
end Bounds614.Subdivision
