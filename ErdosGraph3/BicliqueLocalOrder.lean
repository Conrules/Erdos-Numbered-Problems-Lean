import ErdosGraph3.BicliqueLocalRoot
import Mathlib.Data.Fintype.Perm

/-!
# Ordering a side away from the fixed endpoint

Given one fixed vertex, listing the other vertices recovers
both the original set and the permutation used to order it.
-/

noncomputable section
namespace Bounds560.Local
open Finset SimpleGraph Real Bounds567.Packing RamseyGaps.Local
open scoped Classical Nat

variable {V : Type} {G F : SimpleGraph V} {P Q : Finset V} {x y i j : V}
  {m n k b d : ℕ} {S T B : Finset (Sym2 V)}

abbrev Order (k : ℕ) := Equiv.Perm (Fin k)

def listTail (h : #P = k+1) (a : x ∈ P) (p : Order k) (i : Fin k) : V :=
  let e := equivFinOfCardEq (show #(P.erase x) = k by rw [card_erase_of_mem a,h];omega)
  (e.symm (p i)).val

lemma in_tail (h : #P = k+1) (a : x ∈ P) (p : Order k) (i : Fin k) :
    listTail h a p i ≠ x ∧ listTail h a p i ∈ P :=
  mem_erase.mp (show listTail h a p i ∈ P.erase x from (Equiv.symm
    (equivFinOfCardEq (show #(P.erase x) = k by rw [card_erase_of_mem a,h];omega)) (p i)).property)

lemma recover (h : #P = k+1) (a : x ∈ P) (p : Order k) :
    insert x (univ.image (listTail h a p)) = P := by
  apply Subset.antisymm
  · refine insert_subset a ?_
    intro y j
    obtain ⟨i,_,rfl⟩ := mem_image.mp j
    exact (in_tail h a p i).2
  intro y j
  apply mem_insert.mpr
  by_cases b : y = x
  · exact Or.inl b
  right
  let e := equivFinOfCardEq (show #(P.erase x) = k by rw [card_erase_of_mem a,h];omega)
  let t : P.erase x := ⟨y,mem_erase.mpr ⟨b,j⟩⟩
  refine mem_image.mpr ⟨p.symm (e t),mem_univ _,?_⟩
  change (e.symm (p (p.symm (e t)))).val = y
  rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]

lemma recover_pair {p q : Order k} (h : #P = k+1) (a : x ∈ P) (g : #Q = k+1) (b : x ∈ Q)
    (u : ∀ i, listTail h a p i = listTail g b q i) : P = Q ∧ p = q := by
  have w := funext u
  have f : P = Q := (recover h a p).symm.trans (by rw [w,recover])
  subst Q
  refine ⟨rfl,Equiv.ext fun i => ?_⟩
  let e := equivFinOfCardEq (show #(P.erase x) = k by rw [card_erase_of_mem a,h];omega)
  exact e.symm.injective (Subtype.ext (u i))
#print axioms in_tail
#print axioms recover
#print axioms recover_pair
end Bounds560.Local
