import ErdosGraph3.ConfigLinkColex

/-!
# Subedges on at most r + u vertices

Every r-edge has binom(r,u) faces of size u. On a ground
set of size at most r+u a face has at most that many
completions. Double counting gives the required expansion.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


abbrev faces (F : Finset (Finset V)) (u : ℕ) := F.biUnion (powersetCard u)

lemma mem_faces : f ∈ faces F u ↔ ∃ e ∈ F, f ⊆ e ∧ #f = u := by
  simp only [faces,mem_biUnion,mem_powersetCard]

lemma completions {D : Finset V} (l : #D ≤ r+u) (p : F ⊆ D.powersetCard r)
    (i : f ∈ faces F u) :
    #(F.filter (fun e => f ⊆ e)) ≤ r.choose u := by
  obtain ⟨e,h,b,c⟩ := mem_faces.mp i
  obtain ⟨m,j⟩ := mem_powersetCard.mp (p h)
  have q : #((D \ f).powersetCard (r-u)) ≤ r.choose u := by
    rw [card_powersetCard,card_sdiff_of_subset (b.trans m),c]
    exact (Nat.choose_le_choose _ (by omega : #D - u ≤ r)).trans
      (Nat.choose_symm (by have := card_le_card b; omega)).le
  refine le_trans (card_le_card_of_injOn (fun e => e \ f) ?_ ?_) q
  · intro g a
    obtain ⟨z,y⟩ := mem_filter.mp a
    obtain ⟨o,t⟩ := mem_powersetCard.mp (p z)
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff o (Subset.refl _),
      by rw [card_sdiff_of_subset y,t,c]⟩
  · intro g a w d x
    have y := congrArg (fun e => e ∪ f) x
    change g \ f ∪ f = w \ f ∪ f at y
    rwa [sdiff_union_of_subset (mem_filter.mp a).2,
      sdiff_union_of_subset (mem_filter.mp d).2] at y

theorem small_ground {D : Finset V} (q : u ≤ r) (l : #D ≤ r+u)
    (p : F ⊆ D.powersetCard r) : #F ≤ #(faces F u) := by
  apply le_of_mul_le_mul_right _ (Nat.choose_pos q)
  apply card_mul_le_card_mul (fun (e f : Finset V) => f ⊆ e)
  · intro e m
    have a : e.powersetCard u ⊆ (faces F u).bipartiteAbove
        (fun (e f : Finset V) => f ⊆ e) e := by
      intro f i
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨e,m,i⟩,(mem_powersetCard.mp i).1⟩
    simpa only [card_powersetCard,(mem_powersetCard.mp (p m)).2] using card_le_card a
  · exact fun _ i => completions l p i

#print axioms completions
#print axioms small_ground
end Bounds1157.Links
