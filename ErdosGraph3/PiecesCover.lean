import ErdosGraph3.PiecesAttach

/-!
# A vertex cover controls descent into red neighbourhoods

Let C be a vertex cover of P, of size j+1. In a P-free
colouring a red clique on j+1 vertices has fewer than |P−C|
common red neighbours if |P−C| is positive. One red-neighbourhood
restriction decreases j by one.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {U V W : Type*} {P : SimpleGraph U} {R : SimpleGraph V} {H : SimpleGraph W}
  {S T A B : Finset W} {Y Z : Finset V} {C : Finset U}
  {a b c d i j k m n : ℕ}

def Covers (P : SimpleGraph U) (C : Finset U) :=
  ∀ ⦃x y⦄, P.Adj x y → x ∈ C ∨ y ∈ C

def Limited (R : SimpleGraph V) (Y : Finset V) (a j : ℕ) : Prop :=
  ∀ I ⊆ Y, #I = j+1 → (∀ x ∈ I, ∀ y ∈ I, x ≠ y → R.Adj x y) →
    ∀ Z ⊆ Y, (∀ x ∈ I, ∀ y ∈ Z, R.Adj x y) → #Z < a

lemma limited_of_cover [Fintype U] (c : Covers P C) (card : #C = j+1)
    (rest : #(univ \ C) ≤ a) (no : ¬ P ⊑ R) (Y : Finset V) : Limited R Y a j := by
  intro I _ eq clique Z _ adj
  by_contra! big
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card C ≤ Fintype.card I by simp [card,eq])
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (univ \ C : Finset U) ≤ Fintype.card Z by
      simpa only [Fintype.card_coe] using rest.trans big)
  let f (x : U) := if hx : x ∈ C then (u ⟨x,hx⟩).val
    else (v ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩).val
  have touch (x y : U) (hx : x ∈ C) (hy : y ∉ C) : R.Adj (f x) (f y) := by
    unfold f
    rw [dif_pos hx,dif_neg hy]
    exact adj _ (u _).property _ (v _).property
  have inj : Function.Injective f := by
    intro x y e
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · unfold f at e
      rw [dif_pos hx,dif_pos hy] at e
      exact congrArg Subtype.val (u.injective (Subtype.ext e))
    · exact ((touch x y hx hy).ne e).elim
    · exact ((touch y x hy hx).ne e.symm).elim
    unfold f at e
    rw [dif_neg hx,dif_neg hy] at e
    exact congrArg Subtype.val (v.injective (Subtype.ext e))
  have inside (x : U) (hx : x ∈ C) : f x ∈ I := by
    unfold f
    rw [dif_pos hx]
    exact (u _).property
  apply no
  refine ⟨⟨⟨f,?_⟩,inj⟩⟩
  intro x y e
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
  · exact clique _ (inside x hx) _ (inside y hy) (inj.ne e.ne)
  · exact touch _ _ hx hy
  · exact (touch _ _ hy hx).symm
  exact ((c e).elim hx hy).elim

lemma Limited.zero (l : Limited R Y a 0) (x : V) (hx : x ∈ Y) : deg R Y x < a := by
  apply l {x} (singleton_subset_iff.mpr hx) (by simp) _ _ near_subset
  · intro i hi y hy
    rw [mem_singleton.mp hi]
    exact (mem_near.mp hy).2
  intro i hi y hy ne
  exact (ne ((mem_singleton.mp hi).trans (mem_singleton.mp hy).symm)).elim

lemma Limited.down (l : Limited R Y a (j+1)) {x : V} (hx : x ∈ Y) :
    Limited R (near R Y x) a j := by
  intro I sub card clique Z sz adj
  have f (y) (hy : y ∈ I) := (mem_near.mp (sub hy)).2
  have out : x ∉ I := fun h => (f _ h).ne rfl
  apply l (insert x I) (insert_subset hx (sub.trans near_subset))
    (by rw [card_insert_of_notMem out,card]) _ Z (sz.trans near_subset)
  · intro y hy z hz
    rcases mem_insert.mp hy with rfl|hi
    · exact (mem_near.mp (sz hz)).2
    exact adj _ hi _ hz
  intro y hy z hz ne
  rcases mem_insert.mp hy with rfl|hi <;> rcases mem_insert.mp hz with rfl|hj
  · exact (ne rfl).elim
  · exact f _ hj
  · exact (f _ hi).symm
  exact clique _ hi _ hj ne

#print axioms limited_of_cover
#print axioms Limited.zero
#print axioms Limited.down
end Bounds568
