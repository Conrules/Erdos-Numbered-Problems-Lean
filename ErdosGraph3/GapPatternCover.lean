import ErdosGraph3.GapPatternErase

/-!
# Covering all the rejected extensions

Sum the encoding costs over constraints activated by x.
-/

noncomputable section
namespace RamseyGaps.Pattern
open Finset Real
open RamseyGaps.Local (System active)
open scoped Classical

variable {V : Type} {F : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b d : ℕ} {a z M : ℝ}
  {C : Finset V → Finset (Finset V)}

lemma encoding (C : Finset V → Finset (Finset V)) (F : Finset (Finset V)) (e : x ∈ S) :
    extensions C F (S.erase x) x ⊆ good C F S ∪ (active F S x).biUnion (fill C F S) := by
  intro T i
  obtain ⟨g,p⟩ := remove e i
  apply mem_union.mpr
  by_cases h : T ∈ good C F S
  · exact Or.inl h
  right
  rw [mem_good,not_and_or] at h
  replace h := h.resolve_left (not_not.mpr g)
  push Not at h
  obtain ⟨B,j,b,r⟩ := h
  have a : x ∈ B := by
    by_contra w
    have q := (mem_good.mp (p B (subset_erase.mpr ⟨b,w⟩))).2 B j le_rfl
    rw [inter_assoc,inter_self] at q
    exact q r
  have u : S \ B ⊆ S.erase x :=
    subset_erase.mpr ⟨sdiff_subset,fun j => (mem_sdiff.mp j).2 a⟩
  exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨j,a,b⟩,erased g (p _ u) r⟩

theorem recurrence (C : Finset V → Finset (Finset V)) (F : Finset (Finset V)) (e : x ∈ S) :
    2 * #(good C F (S.erase x)) ≤
      #(good C F S) + ∑ B ∈ active F S x, #(C B) * #(good C F (S \ B)) := by
  rw [←extensions_size C F (notMem_erase x S)]
  exact (card_le_card (encoding C F e)).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun B _ => fill_size C F S B)) _))
#print axioms encoding
#print axioms recurrence
end RamseyGaps.Pattern
