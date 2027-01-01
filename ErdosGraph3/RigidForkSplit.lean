import ErdosGraph3.RigidForkRefill

/-!
# A three-part obstruction in the critical colouring

After removing a transversal Y, any two red sets of
clique number at most n−3 leave a blue clique of size n−2.
The two red sets may overlap.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear Filter
open scoped Classical

variable {W : Type} {C : SimpleGraph W} {n d k : ℕ}
  {S T U J K X Y Z D P Q : Finset W} {v w x y a b : W}

lemma add_transversal (y : Transversal C T n Y) (p : 3 ≤ n)
    (s : P ⊆ T) (a : Limited C P (n-3)) : Neighbours C T n (Y ∪ P) := by
  refine ⟨union_subset y.sub s,?_,?_⟩
  · intro U i c
    have e := card_sdiff_add_card_inter U Y
    have t : U \ Y ⊆ P := fun _ j =>
      (mem_union.mp (i (mem_sdiff.mp j).1)).resolve_left (mem_sdiff.mp j).2
    have w := a t (fun _ j _ l => c (mem_sdiff.mp j).1 (mem_sdiff.mp l).1)
    have f : #(U ∩ Y) ≤ 1 := by
      refine card_le_one.mpr fun _ j _ l => Classical.byContradiction fun v => ?_
      exact (y.clique (mem_inter.mp j).2 (mem_inter.mp l).2 v).2
        (c (mem_inter.mp j).1 (mem_inter.mp l).1 v)
    omega
  by_contra! v
  obtain ⟨U,i,c,r⟩ := block v
  obtain ⟨x,j,m⟩ := y.meets U (i.trans sdiff_subset) c (by omega)
  exact (mem_sdiff.mp (i j)).2 (mem_union_left _ m)

theorem State.partition (h : State C S n)
    (y : Transversal C (S \ low C S n) n Y)
    (a : P ⊆ (S \ low C S n) \ Y) (b : Q ⊆ (S \ low C S n) \ Y)
    (p : Limited C P (n-3)) (q : Limited C Q (n-3)) :
    ∃ B ⊆ ((S \ low C S n) \ Y) \ (P ∪ Q), Cᶜ.IsClique (B : Set W) ∧ #B = n-2 := by
  have := h.big
  have i := add_transversal y (by omega) (a.trans sdiff_subset) p
  have j := add_transversal y (by omega) (b.trans sdiff_subset) q
  obtain ⟨B,k,c,r⟩ := h.common i j
  refine ⟨B,fun x l => ?_,c,r⟩
  have m := k l
  simp only [Finset.mem_sdiff,Finset.mem_union] at m ⊢
  tauto

#print axioms add_transversal
#print axioms State.partition
end Bounds545.Rigid
