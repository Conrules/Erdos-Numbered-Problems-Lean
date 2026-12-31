import ErdosGraph3.ShadowCluster

/-!
# Accounting for vertices freed by a deletion

The guard only has to contain vertices involved in
conflicts. Vertices that occur in the selected pair
are no longer needed in the new guard.
-/

noncomputable section
namespace Bounds1178
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)}
  {e f g j S : Finset V} {x y z u v w i a b c d : V} {n : ℕ}

lemma shrink_guard (h : BES H) (t : Guard H S)
    (p : e ∈ H) (q : f ∈ H) (a : Near e f) :
    Guard (H \ cluster H e) (S \ (e ∪ f)) := by
  intro g j bg bj b x hx
  obtain ⟨r,nr⟩ := mem_sdiff.mp bg
  obtain ⟨s,ns⟩ := mem_sdiff.mp bj
  have he := center h p
  have hf := mem_cluster.mpr (show f ∈ H ∧ #(e ∪ f) ≤ 4 from ⟨q,a.2⟩)
  have d := near_disjoint h p q r s a b (by rintro rfl; contradiction)
    (by rintro rfl; contradiction) (by rintro rfl; contradiction)
    (by rintro rfl; contradiction)
  exact mem_sdiff.mpr ⟨t r s b hx,fun u => disjoint_left.mp d u hx⟩

lemma restore_center (k : Linear F) (b : F ⊆ H \ cluster H e) :
    Linear (insert e F) := by
  intro g j ag aj c
  rcases mem_insert.mp ag with rfl | hg <;> rcases mem_insert.mp aj with rfl | hj
  · rfl
  · obtain ⟨u,v⟩ := mem_sdiff.mp (b hj)
    exact (v (mem_cluster.mpr ⟨u,c⟩)).elim
  · rw [union_comm] at c
    obtain ⟨u,v⟩ := mem_sdiff.mp (b hg)
    exact (v (mem_cluster.mpr ⟨u,c⟩)).elim
  · exact k hg hj c

lemma non_linear (t : ¬Linear H) : ∃ e ∈ H, ∃ f ∈ H, Near e f := by
  by_contra! a
  apply t
  intro e f p q k
  exact by_contra fun b => a e p f q ⟨b,k⟩

#print axioms shrink_guard
#print axioms restore_center
end Bounds1178
