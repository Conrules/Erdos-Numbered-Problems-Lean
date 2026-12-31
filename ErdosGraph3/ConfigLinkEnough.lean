import ErdosGraph3.ConfigLinkProject

/-!
# Capacity for retaining every edge

Count the disjoint sets of subedges inside the block and
subedges assigned outside it. If all edges are in the block,
the host size alone suffices.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


lemma ambient_room (q : 0 < u) (m : u+s ≤ n) : s ≤ n.choose u := by
  apply le_trans _ (Nat.choose_le_choose _ m)
  induction s with
  | zero => omega
  | succ s ih =>
    rw [← Nat.add_assoc,Nat.choose_succ_left _ _ q]
    have := Nat.choose_pos (by omega : u-1 ≤ u+s)
    omega

theorem enough [Fintype V] (b : Block H B d s) (w : Uniform H (d+u))
    (p : 0 < d) (q : 2 ≤ u) (m : u+s ≤ Fintype.card V)
    {T : Finset V → Finset V} (t : Projection (H \ B) u T) :
    #H ≤ (Fintype.card V).choose u := by
  by_cases i : (H \ B).Nonempty
  · let Y := (ground B).powersetCard u
    let J := (H \ B).image T
    have a : Disjoint Y J := by
      refine disjoint_left.mpr ?_
      intro f h l
      obtain ⟨e,j,rfl⟩ := mem_image.mp l
      obtain ⟨z,r⟩ := mem_powersetCard.mp h
      exact (b.separate w j).1.not_ge (r.ge.trans (card_le_card (subset_inter z (t.sub j))))
    have y : Y ∪ J ⊆ (univ : Finset V).powersetCard u := by
      refine union_subset ?_ ?_
      · exact fun _ h => mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h).2⟩
      · exact fun _ h => mem_powersetCard.mpr ⟨subset_univ _,t.uniform h⟩
    have c := card_le_card y
    rw [card_union_of_disjoint a,card_powersetCard,card_powersetCard,card_univ] at c
    have j : #J = #(H \ B) := card_image_of_injOn t.inj
    have f := b.space w p q i
    have := card_sdiff_add_card_eq_card b.sub
    omega
  · have c := card_sdiff_add_card_eq_card b.sub
    rw [not_nonempty_iff_eq_empty.mp i,card_empty] at c
    have z := b.small
    exact le_trans (by omega : #H ≤ s) (ambient_room (by omega) m)

#print axioms ambient_room
#print axioms enough
end Bounds1157.Links
