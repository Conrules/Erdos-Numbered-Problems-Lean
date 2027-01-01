import ErdosGraph3.RigidForkBase

/-!
# Choosing which clique vertices to retain

Fix one vertex of the unique red n-clique. Only its
n−1 red neighbours outside can see every retained vertex.
Each such neighbour rules out at most one pair of removals.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear Filter
open scoped Classical

variable {W : Type} {C : SimpleGraph W} {n d k : ℕ}
  {S T U J K X Y Z D P Q : Finset W} {v w x y a b : W}

lemma many_pairs (p : 128 ≤ n) : n-1 < (n-1).choose 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6 ≤ n)
  rw [Nat.choose_two_right,show 6+k-1 = k+5 by omega,show k+5-1 = k+4 by omega]
  have r : 2*(k+5+1) ≤ (k+5)*(k+4) := by nlinarith
  omega

variable (h : State C S n)
include h

theorem State.retain :
    ∃ J ⊆ low C S n, #J = n-2 ∧
      ∀ v ∈ S \ low C S n, ¬ J ⊆ near C (low C S n) v := by
  let X := low C S n
  have p := h.big
  have t : #X = n := h.exact_card
  obtain ⟨v,i⟩ := card_pos.mp (show 0 < #X by omega)
  let T := Ear.pool C S X v
  have y : #T = n-1 := (h.transversal i).size
  let f (u : W) := X \ near C X u
  have e := card_erase_add_one i
  have u : ¬ (X.erase v).powersetCard 2 ⊆ T.image f := by
    intro a
    have r := (card_le_card a).trans card_image_le
    rw [card_powersetCard,show #(X.erase v) = n-1 by omega] at r
    exact (many_pairs p).not_ge (r.trans y.le)
  obtain ⟨B,j,z⟩ := not_subset.mp u
  obtain ⟨g,r⟩ := mem_powersetCard.mp j
  have a : B ⊆ X := g.trans (erase_subset _ _)
  have b : #(X \ B) = n-2 := by rw [card_sdiff_of_subset a,r,t]
  refine ⟨X \ B,sdiff_subset,b,?_⟩
  intro w l q
  have d := h.few l
  have k : near C X w = X \ B := (eq_of_subset_of_card_le q (d.trans b.ge)).symm
  have c : v ∈ X \ B := mem_sdiff.mpr ⟨i,fun o => notMem_erase _ _ (g o)⟩
  have m : w ∈ T := Ear.mem_pool.mpr ⟨l,(mem_near.mp (q c)).2.symm⟩
  exact z (mem_image.mpr ⟨w,m,by unfold f;rw [k,sdiff_sdiff_self_left,inter_eq_right.mpr a]⟩)

#print axioms many_pairs
#print axioms State.retain
end Bounds545.Rigid
