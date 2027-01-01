import ErdosGraph3.RigidTriangleUnique

/-!
# A degree gap outside the unique clique

An outside vertex cannot have n−1 red links into the
clique. In the other direction its closed red degree plus
2n−1 must reach R(n,3), by using one blue pair.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y Z F D' Q' : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ q s : W}
  {i k m n f a b d r t N : ℕ} {e : V → W} {b₀ : Bool}


variable (h : State C S n)
include h

lemma State.few (j : v ∈ S \ low C S n) :
    #(near C (low C S n) v) ≤ n-2 := by
  have a := h.big
  by_contra! f
  obtain ⟨T,i,t⟩ := exists_subset_card_eq
    (show n-1 ≤ #(near C (low C S n) v) by omega)
  have b : T ⊆ low C S n := fun _ l => (mem_near.mp (i l)).1
  have e : C.IsClique (T : Set W) := fun _ l _ r => h.red (b l) (b r)
  have k := Ear.extend e (v := v) (fun _ l => (mem_near.mp (i l)).2)
  obtain ⟨d,u⟩ := mem_sdiff.mp j
  have p : #(insert v T) = n := by
    rw [card_insert_of_notMem (fun z => u (b z)),t,Nat.sub_add_cancel (by omega)]
  exact u (h.support (insert_subset d (b.trans (filter_subset _ _))) k p (mem_insert_self _ _))

lemma State.external (j : v ∈ S \ low C S n) :
    R n 3 ≤ #(ball C S v) + (2*n-1) := by
  have a := h.big
  have t := h.few j
  have l : ¬ low C S n ⊆ near C (low C S n) v := by
    intro x
    have := card_le_card x
    have := h.exact_card
    omega
  obtain ⟨w,i,b⟩ := not_subset.mp l
  obtain ⟨y,z⟩ := mem_sdiff.mp j
  have r : Cᶜ.Adj v w := ⟨fun d => z (d.symm ▸ i),fun q => b (mem_near.mpr ⟨i,q⟩)⟩
  have d : low C S n ⊆ S := filter_subset _ _
  have e := (h.joint _ y _ (d i) r).trans (card_union_le _ _)
  rwa [(h.lock d h.red h.exact_card i).2.2] at e

theorem State.separator (i : v ∈ S) :
    v ∈ low C S n ↔ #(ball C S v) = 2*n-1 := by
  constructor
  · exact fun j => (h.lock (filter_subset _ _) h.red h.exact_card j).2.2
  intro q
  have := h.big
  have := h.wide.2
  exact mem_filter.mpr ⟨i,by omega⟩

#print axioms State.few
#print axioms State.external
#print axioms State.separator
end Bounds545.Rigid
