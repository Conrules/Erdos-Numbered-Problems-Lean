import ErdosGraph3.RigidForkKeep

/-!
# Safe red neighbourhoods at the two new vertices

Adjoining all retained roots preserves the bound of n−2
on the red clique number of a set outside the core.
A clique using a retained root has at most one vertex
outside the core.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear Filter
open scoped Classical

variable {W : Type} {C : SimpleGraph W} {n d k : ℕ}
  {S T U J K X Y Z D P Q : Finset W} {v w x y a b : W}

variable (h : State C S n)
include h

lemma State.cross (i : J ⊆ low C S n) (s : #J = n-2)
    (e : ∀ v ∈ S \ low C S n, ¬ J ⊆ near C (low C S n) v)
    (p : P ⊆ S \ low C S n) (r : Limited C P (n-2)) : Limited C (J ∪ P) (n-2) := by
  intro U j c
  by_cases w : U ⊆ P
  · exact r w c
  obtain ⟨x,l,z⟩ := not_subset.mp w
  have t : x ∈ J := (mem_union.mp (j l)).resolve_right z
  have a : U \ J ⊆ Ear.pool C S (low C S n) x := by
    intro y b
    obtain ⟨d,f⟩ := mem_sdiff.mp b
    exact Ear.mem_pool.mpr ⟨p ((mem_union.mp (j d)).resolve_left f),
      c l d (fun g => f (g ▸ t))⟩
  have b := (h.transversal (i t)).clique
  have f : #(U \ J) ≤ 1 := card_le_one.mpr fun _ m _ d =>
    Classical.byContradiction fun g => (b (a m) (a d) g).2
      (c (mem_sdiff.mp m).1 (mem_sdiff.mp d).1 g)
  have g := card_sdiff_add_card_inter U J
  have k := card_le_card (inter_subset_right : U ∩ J ⊆ J)
  by_contra! u
  have y := eq_of_subset_of_card_le (inter_subset_right : U ∩ J ⊆ J) (by omega)
  obtain ⟨v,jv⟩ := card_pos.mp (show 0 < #(U \ J) by omega)
  obtain ⟨v',o⟩ := mem_sdiff.mp jv
  apply e v (p ((mem_union.mp (j v')).resolve_left o))
  intro w m
  have w' : w ∈ U := (mem_inter.mp (show w ∈ U ∩ J by rwa [y])).1
  exact mem_near.mpr ⟨i m,c v' w' (fun b => o (b.symm ▸ m))⟩

lemma State.remaining (i : J ⊆ low C S n) (s : #J = n-2) :
    Avoid C (J ∪ (S \ low C S n)) (n-1) (n-1) ∧
      #(J ∪ (S \ low C S n)) + 2 = RamseyGaps.diag n := by
  have p := h.big
  have f := h.exact_card
  have a : low C S n ⊆ S := filter_subset _ _
  have w : ¬ low C S n ⊆ J := fun v => by have := card_le_card v;omega
  obtain ⟨v,j,l⟩ := not_subset.mp w
  have t : J ∪ (S \ low C S n) ⊆ S.erase v := by
    refine union_subset (fun _ m => mem_erase.mpr ⟨fun b => l (b ▸ m),a (i m)⟩) ?_
    exact fun _ m => mem_erase.mpr ⟨fun b => (mem_sdiff.mp m).2 (b.symm ▸ j),(mem_sdiff.mp m).1⟩
  have d : Disjoint J (S \ low C S n) :=
    disjoint_left.mpr fun _ m b => (mem_sdiff.mp b).2 (i m)
  refine ⟨(h.erase j).restrict t,?_⟩
  rw [card_union_of_disjoint d]
  have := h.exact_order
  have := card_sdiff_add_card_eq_card a
  omega

#print axioms State.cross
#print axioms State.remaining
end Bounds545.Rigid
