import ErdosGraph3.OctetCross
import Mathlib.Tactic.IntervalCases

/-!
# At most fifteen rejected colour pairs

Every rejected pair joins different odd parts. Count both
orientations. If the cut is empty, two odd parts give at most
30 ordered pairs. For a cut of size one there are three parts
and b(7-b) ≤ 3b+3 for each odd size b. A larger cut leaves
at most six colours to pair.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

variable {G : SimpleGraph I} (h : Barrier G)

def across := h.parts.biUnion fun B => B ×ˢ (h.cutᶜ \ B)

theorem across_mem {e : Label} (hc : Cross h e) : e ∈ across h := by
  obtain ⟨B,hb,C,hc,ne,i,j⟩ := hc
  refine mem_biUnion.mpr ⟨B,hb,mem_product.mpr ⟨i,mem_sdiff.mpr ⟨?_,?_⟩⟩⟩
  · exact mem_compl.mpr (disjoint_left.mp (h.off C hc) j)
  exact disjoint_left.mp (h.apart hc hb ne.symm) j

theorem across_sum : #(across h) ≤ ∑ B ∈ h.parts, #B*(8-#h.cut-#B) := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro B hb
  have hs : B ⊆ h.cutᶜ := fun _ hi => mem_compl.mpr (disjoint_left.mp (h.off B hb) hi)
  rw [card_product,card_sdiff_of_subset hs,card_compl,Fintype.card_fin]

theorem across_bound (ho : ∀ B ∈ h.parts, Odd #B) (hc : #h.parts = #h.cut+2) :
    #(across h) ≤ 30 := by
  have sub : h.parts.biUnion id ⊆ h.cutᶜ := by
    intro i hi
    obtain ⟨B,hb,hi⟩ := mem_biUnion.mp hi
    exact mem_compl.mpr (disjoint_left.mp (h.off B hb) hi)
  have hs := card_le_card sub
  rw [card_biUnion h.apart,card_compl,Fintype.card_fin] at hs
  simp only [id] at hs
  have bd (b : ℕ) (hb : b ≤ 8) (odd : Odd b) :
      b*(8-b) ≤ 15 ∧ b*(7-b) ≤ 3*b+3 := by
    rw [Nat.odd_iff] at odd
    interval_cases b <;> first | decide | contradiction
  have each (B : Finset I) (hb : B ∈ h.parts) :=
    bd #B (by simpa [I] using card_le_univ B) (ho B hb)
  apply (across_sum h).trans
  by_cases z : #h.cut = 0
  · rw [z,Nat.sub_zero]
    apply (sum_le_sum fun B hb => (each B hb).1).trans
    rw [sum_const,smul_eq_mul]
    omega
  by_cases o : #h.cut = 1
  · rw [o]
    apply (sum_le_sum fun B hb => (each B hb).2).trans
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul]
    omega
  have small (B : Finset I) (hb : B ∈ h.parts) : #B*(8-#h.cut-#B) ≤ #B*5 := by
    have := Nat.odd_iff.mp (ho B hb)
    exact Nat.mul_le_mul_left _ (by omega)
  apply (sum_le_sum small).trans
  rw [← sum_mul]
  omega

theorem rejected_count (ho : ∀ B ∈ h.parts, Odd #B)
    {R : Finset Label} (hs : R ⊆ pairs)
    (hr : ∀ e ∈ R, #h.parts = #h.cut+2 ∧ Cross h e) :
    #R ≤ 15 := by
  by_cases eh : R.Nonempty
  · obtain ⟨e,he⟩ := eh
    have bd := across_bound h ho (hr e he).1
    have dis : Disjoint R (R.image Prod.swap) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hy
      exact (in_pairs.mp (hs hij)).asymm (in_pairs.mp (hs hx))
    have sub : R ∪ R.image Prod.swap ⊆ across h := by
      intro x hx
      rcases mem_union.mp hx with hx|hx
      · exact across_mem h (hr _ hx).2
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨B,hb,C,hc,ne,i,j⟩ := (hr y hy).2
      exact across_mem h ⟨C,hc,B,hb,ne.symm,j,i⟩
    have ht := card_le_card sub
    rw [card_union_of_disjoint dis,card_image_of_injective _ Prod.swap_injective] at ht
    omega
  rw [not_nonempty_iff_eq_empty.mp eh,card_empty]
  decide

#print axioms across_bound
#print axioms rejected_count
end Bounds811.Octet
