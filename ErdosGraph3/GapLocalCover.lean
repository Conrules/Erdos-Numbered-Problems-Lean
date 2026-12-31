import ErdosGraph3.GapLocalErase

/-!
# Counting the failed extensions

Every new failure involves the new variable. Cover the
failed extensions by the images of the erasure encodings.
-/

noncomputable section
namespace RamseyGaps.Local
open Finset Real
open scoped Classical

variable {V : Type} {F : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b d : ℕ} {a z : ℝ}

lemma encoding (F : Finset (Finset V)) (e : x ∈ S) :
    extensions F (S.erase x) x ⊆ good F S ∪ (active F S x).biUnion (fill F S) := by
  intro T i
  obtain ⟨g,p⟩ := remove e i
  apply mem_union.mpr
  by_cases h : T ∈ good F S
  · exact Or.inl h
  right
  rw [mem_good,not_and_or] at h
  replace h := h.resolve_left (not_not.mpr g)
  push Not at h
  obtain ⟨B,j,b,r⟩ := h
  have q : B ⊆ T ∨ Disjoint B T := by tauto
  have a : x ∈ B := by
    by_contra w
    have z := (mem_good.mp (p B (subset_erase.mpr ⟨b,w⟩))).2 B j le_rfl
    rcases q with t|t
    · exact z.1 (subset_inter t le_rfl)
    exact z.2 (t.mono_right inter_subset_left)
  have u : S \ B ⊆ S.erase x := by
    intro y l
    obtain ⟨v,w⟩ := mem_sdiff.mp l
    exact mem_erase.mpr ⟨fun o => w (o ▸ a),v⟩
  exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨j,a,b⟩,erased g (p _ u) q⟩

theorem recurrence (F : Finset (Finset V)) (e : x ∈ S) :
    2 * #(good F (S.erase x)) ≤
      #(good F S) + ∑ B ∈ active F S x, 2 * #(good F (S \ B)) := by
  rw [←extensions_size F (notMem_erase x S)]
  exact (card_le_card (encoding F e)).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun B _ => fill_size F S B)) _))
#print axioms encoding
#print axioms recurrence
end RamseyGaps.Local
