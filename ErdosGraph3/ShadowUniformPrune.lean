import ErdosGraph3.ShadowUniformCluster

/-!
# Making an r-uniform family linear at cost at most 2n/(r+1)

Keep one centre per pruning step. At most two other
edges are discarded and at least r+1 vertices cease
to occur in violations.
-/

noncomputable section
namespace Bounds1178.Blocks
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)} {h n : ℕ}
  {e f g j D : Finset V} {i x y z u v w : V} {ε : ℝ}

lemma shrink_guard (a0 : Free H h) (t : Guard H h D)
    (p : e ∈ H) (q : f ∈ H) (a : Near h e f) :
    Guard (H \ cluster H h e) h (D \ (e ∪ f)) := by
  intro g j bg bj b x hx
  obtain ⟨r,nr⟩ := mem_sdiff.mp bg
  obtain ⟨s,ns⟩ := mem_sdiff.mp bj
  have he := center a0 p
  have hf := mem_cluster.mpr (show f ∈ H ∧ #(e ∪ f) ≤ 2*h+2 from ⟨q,a.2⟩)
  have d := separate_bad a0 p q r s a b (by rintro rfl; contradiction)
    (by rintro rfl; contradiction) (by rintro rfl; contradiction)
    (by rintro rfl; contradiction)
  exact mem_sdiff.mpr ⟨t r s b hx,fun u => disjoint_left.mp d u hx⟩

lemma restore_center (k : Linear F h) (b : F ⊆ H \ cluster H h e) :
    Linear (insert e F) h := by
  intro g j ag aj c
  rcases mem_insert.mp ag with rfl | hg <;> rcases mem_insert.mp aj with rfl | hj
  · rfl
  · obtain ⟨u,v⟩ := mem_sdiff.mp (b hj)
    exact (v (mem_cluster.mpr ⟨u,c⟩)).elim
  · rw [union_comm] at c
    obtain ⟨u,v⟩ := mem_sdiff.mp (b hg)
    exact (v (mem_cluster.mpr ⟨u,c⟩)).elim
  · exact k hg hj c

lemma non_linear (t : ¬Linear H h) : ∃ e ∈ H, ∃ f ∈ H, Near h e f := by
  by_contra! a
  apply t
  intro e f p q k
  exact by_contra fun b => a e p f q ⟨b,k⟩

theorem prune {H : Finset (Finset V)} {D : Finset V} (a : Free H h) (t : Guard H h D) :
    ∃ F ⊆ H, Linear F h ∧ (h+3)*#H ≤ (h+3)*#F + 2*#D := by
  by_cases k : Linear H h
  · exact ⟨H,Subset.rfl,k,by omega⟩
  obtain ⟨e,p,f,q,z⟩ := non_linear k
  have c : cluster H h e ⊆ H := filter_subset _ _
  have b : H \ cluster H h e ⊆ H := sdiff_subset
  have m := card_sdiff_add_card_eq_card (t p q z)
  have l := union_size a p q z.1
  obtain ⟨F,d,u,v⟩ := prune (a.mono b) (shrink_guard a t p q z)
  refine ⟨insert e F,insert_subset p (d.trans b),restore_center u d,?_⟩
  have ne : e ∉ F := fun g => (mem_sdiff.mp (d g)).2 (center a p)
  rw [card_insert_of_notMem ne]
  have x := congrArg (fun w => (h+3)*w) (card_sdiff_add_card_eq_card c)
  have y := Nat.mul_le_mul_left (h+3) (small a p)
  linarith only [m,l,v,x,y]
termination_by #D
decreasing_by omega

theorem linearize [Fintype V] (a : Free H h) :
    ∃ F ⊆ H, Linear F h ∧ (h+3)*#H ≤ (h+3)*#F + 2*Fintype.card V := by
  rw [← card_univ]
  exact prune a (fun _ _ _ _ _ => subset_univ _)

#print axioms shrink_guard
#print axioms restore_center
#print axioms prune
#print axioms linearize
end Bounds1178.Blocks
