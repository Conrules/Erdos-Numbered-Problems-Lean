import ErdosGraph3.OctetBlockers
import ErdosGraph3.OctetPoles
import ErdosGraph3.RainbowMultiplicity

/-!
# A fourth-power bound at a pair of poles

The middle vertices are unordered. For each distinct pair of
poles choose a set meeting every rainbow K(2,4) there. The sets
may be chosen so their fourth powers are at most 15³ times the
corresponding copy counts.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {c : V → V → I} {x y : V}

theorem copies_eq (c : V → V → I) (ne : x ≠ y) :
    copies (c x) (c y) (others x y) = copiesAt c x y := by
  ext Z
  rw [mem_copies]
  have hs : Z ⊆ others x y ↔ ∀ z ∈ Z, x ≠ z ∧ y ≠ z := by
    simp [Finset.subset_iff,others]
  simp only [hs,copiesAt,mem_filter,mem_univ,true_and,Fintype.card_fin]
  constructor
  · rintro ⟨h,sz,bij⟩
    exact ⟨ne,by omega,h,bij⟩
  rintro ⟨_,sz,h,bij⟩
  exact ⟨h,by omega,bij⟩

theorem of_avoiding {B : Finset V} (h : Avoiding c x y B) :
    Rainbow (c x) (c y) (others x y \ B) := by
  obtain ⟨_,Z,sz,hz,bij⟩ := h
  rw [Fintype.card_fin] at sz
  refine ⟨Z,?_,by omega,bij⟩
  intro z h
  obtain ⟨a,b,l⟩ := hz z h
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,a,b⟩,l⟩

theorem hit_at (c : V → V → I) (x y : V) :
    ∃ B : Finset V, (¬ Avoiding c x y B) ∧ #B^4 ≤ 15^3 * #(copiesAt c x y) := by
  by_cases ne : x = y
  · exact ⟨∅,fun h => h.1 ne,by simp⟩
  obtain ⟨B,_,h,bd⟩ := blockers (c x) (c y) (others x y)
  rw [copies_eq c ne] at bd
  exact ⟨B,fun ha => h (of_avoiding ha),bd⟩

theorem strong_fourth {t : ℕ} (h : StrongPair c t x y) :
    (t+1)^4 ≤ 15^3 * #(copiesAt c x y) := by
  obtain ⟨B,no,bd⟩ := hit_at c x y
  have ht : t < #B := lt_of_not_ge (fun le => no (h B le))
  exact (Nat.pow_le_pow_left ht 4).trans bd

#print axioms copies_eq
#print axioms hit_at
#print axioms strong_fourth
end Bounds811.Octet
