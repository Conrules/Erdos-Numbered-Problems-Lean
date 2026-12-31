import ErdosGraph3.PlaneRepairDiscrete
import Mathlib.Combinatorics.Configuration
import Mathlib.Data.Set.Card

/-!
# Specialization to finite projective planes

Use Mathlib's projective planes, with the cardinality of a
set on a line as in the Formal Conjectures statement of #1159.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

open Configuration
open Configuration.ProjectivePlane

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
  {S : Finset P} {d C : ℕ} {x : ℝ}

variable (P) in
def blocks (l : L) : Finset P := univ.filter fun p => p ∈ l

omit [Fintype L] [ProjectivePlane P L] in
lemma mem_blocks {p : P} {l : L} : p ∈ blocks P l ↔ p ∈ l := by simp [blocks]

theorem projective (P L : Type) [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] : Family (blocks P : L → _) (order P L+1) := by
  refine ⟨by omega,?_,?_,?_⟩
  · intro i
    rw [← pointCount_eq P i,pointCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
    rfl
  · intro i j h
    rw [card_le_one]
    intro a v b w
    simp only [mem_inter,mem_blocks] at v w
    exact (Nondegenerate.eq_or_eq v.1 w.1 v.2 w.2).resolve_right h
  rw [card_lines P L]
  nlinarith

omit [Fintype L] [ProjectivePlane P L] in
theorem incidence (S : Finset P) (l : L) :
    ((S : Set P) ∩ {p : P | p ∈ l}).ncard = hits (blocks P) S l := by
  have h : ((S : Set P) ∩ {p : P | p ∈ l}) = ↑(blocks P l ∩ S) := by
    ext p
    simp [mem_blocks,and_comm]
  rw [h,Set.ncard_coe_finset]
  rfl
#print axioms projective
#print axioms incidence
end Bounds1159
