import ErdosGraph3.InducedNineOffsets

/-!
# Selecting paths in the bipartite network

The number of selected paths is at most the product of the two
branch counts. Thus any supported selection uses two branches on each side.
-/

noncomputable section
namespace Bounds614.Nine
open Finset SimpleGraph Real
open scoped Classical

open Sum (inl inr)
open Assembly (Witness)
open Subdivision
open Junction (SafeAt share)

variable {P : Finset Cell} {A : Finset Branch} {j i : Fin 3}
  {k n m t r : ℕ}

/-- Total reduced length, before paying the one unit for identification. -/
def lengthSum (k : ℕ) := 9*(k/4) + extra (residue k)

def net (k : ℕ) (p : 40 ≤ k) : Network Branch Cell where
  src a := inl a.1
  dst a := inr a.2
  span a := k/4 + delta (residue k) a
  proper _ := by simp
  large _ := by omega

variable {p : 40 ≤ k}

lemma paths (p : 40 ≤ k) (P : Finset Cell) :
    total (net k p) P = #P*(k/4) + ∑ a ∈ P, delta (residue k) a := by
  simp only [total,net,sum_add_distrib,sum_const,smul_eq_mul]

lemma length_all (p : 40 ≤ k) : total (net k p) univ =
    lengthSum k + if residue k = 2 then 1 else 0 := by
  rw [paths,offsets,show #(univ : Finset Cell) = 9 by decide,lengthSum,add_assoc]

lemma within (h : Ends (net k p) A P) : P ⊆ A.toLeft ×ˢ A.toRight := by
  intro a i
  rw [mem_product,mem_toLeft,mem_toRight]
  exact h _ i

lemma two_parts (h : Ends (net k p) A P) (e : P.Nonempty) (b : #A ≤ #P) :
    2 ≤ #A.toLeft ∧ 2 ≤ #A.toRight := by
  have w := card_le_card (within h)
  rw [card_product] at w
  have s := card_toLeft_add_card_toRight (u:=A)
  obtain ⟨a,i⟩ := e
  obtain ⟨y,z⟩ := mem_product.mp (within h i)
  have := card_pos.mpr (show A.toLeft.Nonempty from ⟨_,y⟩)
  have := card_pos.mpr (show A.toRight.Nonempty from ⟨_,z⟩)
  have l : 2 ≤ #A.toLeft := by
    by_contra! y
    have := Nat.mul_le_mul_right (#A.toRight) (by omega : #A.toLeft ≤ 1)
    omega
  refine ⟨l,?_⟩
  by_contra! y
  have := Nat.mul_le_mul_left (#A.toLeft) (by omega : #A.toRight ≤ 1)
  omega

#print axioms paths
#print axioms length_all
#print axioms within
#print axioms two_parts
end Bounds614.Nine
