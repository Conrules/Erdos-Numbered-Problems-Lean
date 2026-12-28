import ErdosGraph3.BridgeBook

/-!
# Choosing between two disjoint sets of sites

A vertex cannot conflict with both choices. At least one choice therefore
leaves half the second host free of all cross-conflicts, including equality.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {B U I S : Finset V} {T A : Finset W} {x z : V} {N D F d : ℕ}

def outside (G : SimpleGraph V) (B U : Finset V) :=
  B.filter (fun b => ∀ i ∈ U, ¬clash G b i)

variable {t : ℕ}

lemma halve (cap : 2 * t ≤ #I)
    (unique : ∀ b ∈ B, ∀ i ∈ I, ∀ j ∈ I, clash G b i → clash G b j → i = j) :
    ∃ U ⊆ I, #U = t ∧ #B ≤ 2 * #(outside G B U) := by
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq (show t ≤ #I by omega)
  obtain ⟨R,rs,rz⟩ := exists_subset_card_eq (show t ≤ #(I \ U) by
    rw [card_sdiff_of_subset sub]; omega)
  have part : B ⊆ outside G B U ∪ outside G B R := by
    intro b hb
    by_cases h : ∀ i ∈ U, ¬clash G b i
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,h⟩)
    push Not at h
    obtain ⟨i,hi,e⟩ := h
    apply mem_union_right
    refine mem_filter.mpr ⟨hb,?_⟩
    intro j hj f
    obtain ⟨ji,nj⟩ := mem_sdiff.mp (rs hj)
    exact nj ((unique b hb i (sub hi) j ji e f) ▸ hi)
  have a := (card_le_card part).trans (card_union_le _ _)
  by_cases ok : #B ≤ 2 * #(outside G B U)
  · exact ⟨U,sub,sz,ok⟩
  exact ⟨R,rs.trans sdiff_subset,rz,by omega⟩

lemma separate (no : ¬ H5 ⊑ G) (ne : z ≠ x) (many : 3 ≤ #I)
    (ax : ∀ i ∈ I, G.Adj x i) (az : ∀ i ∈ I, G.Adj z i)
    (xb : ∀ b ∈ B, G.Adj x b) (zb : z ∉ B) (cap : 2*t ≤ #I) :
    ∃ U ⊆ I, #U = t ∧ ∃ C ⊆ B, #B ≤ 2 * #C ∧ ∀ b ∈ C, ∀ i ∈ U, ¬clash G b i := by
  obtain ⟨U,sub,sz,h⟩ := halve cap (B := B) (G := G) (fun b hb =>
    common_unique no ne many ax az (xb _ hb) (fun e => zb (e.symm ▸ hb)))
  exact ⟨U,sub,sz,_,filter_subset _ _,h,fun _ hb => (mem_filter.mp hb).2⟩

#print axioms halve
#print axioms separate
end Bounds567.Packing
