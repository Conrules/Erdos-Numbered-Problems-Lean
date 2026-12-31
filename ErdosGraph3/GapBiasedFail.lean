import ErdosGraph3.GapBiasedFill

/-!
# Reconstructing the violated constraint

An extension that violates a colour restriction has a
monochromatic constraint containing the new variable.
The remaining variables still have a valid colouring.
-/

noncomputable section
namespace RamseyGaps.Biased
open Finset Real RamseyGaps.Local
open scoped Classical

variable {V : Type} {F H C D : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b c d r s : ℕ} {a w z : ℝ}

lemma domain (b : x ∈ B) : S \ B ⊆ S.erase x :=
  subset_erase.mpr ⟨sdiff_subset,fun j => (mem_sdiff.mp j).2 b⟩

lemma red_fail (e : x ∈ S) (i : T ∈ extend F H (S.erase x) x) (h : ¬safe F T) :
    T ∈ (active F S x).biUnion (red_fill F H S) := by
  obtain ⟨g,p⟩ := from_extension e i
  unfold safe at h
  push Not at h
  obtain ⟨B,j,t⟩ := h
  have s := t.trans g
  have a : x ∈ B := by
    by_contra w
    have u := (mem_valid.mp (p B (subset_erase.mpr ⟨s,w⟩))).2.1
    exact u B j (subset_inter t le_rfl)
  refine mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨j,a,s⟩,mem_image.mpr ⟨_,p _ (domain a),?_⟩⟩
  ext y
  simp only [mem_union,mem_inter,mem_sdiff]
  exact ⟨fun q => q.elim And.left (fun v => t v),
    fun v => or_iff_not_imp_right.mpr fun b => ⟨v,g v,b⟩⟩

lemma blue_fail (e : x ∈ S) (i : T ∈ extend F H (S.erase x) x) (h : ¬safe H (S \ T)) :
    T ∈ (active H S x).biUnion (blue_fill F H S) := by
  obtain ⟨g,p⟩ := from_extension e i
  unfold safe at h
  push Not at h
  obtain ⟨B,j,t⟩ := h
  have s : B ⊆ S := t.trans sdiff_subset
  have a : x ∈ B := by
    by_contra w
    have u := (mem_valid.mp (p B (subset_erase.mpr ⟨s,w⟩))).2.2
    exact u B j fun y v => mem_sdiff.mpr ⟨v,fun r =>
      (mem_sdiff.mp (t v)).2 (mem_inter.mp r).1⟩
  refine mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨j,a,s⟩,?_⟩
  have u := p _ (domain a)
  have b : T ⊆ S \ B :=
    fun y v => mem_sdiff.mpr ⟨g v,fun r => (mem_sdiff.mp (t r)).2 v⟩
  rw [inter_eq_left.mpr b] at u
  exact u
#print axioms red_fail
#print axioms blue_fail
end RamseyGaps.Biased
