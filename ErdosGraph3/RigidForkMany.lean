import ErdosGraph3.RigidForkCount

/-!
# Exponentially many red cliques at each transversal vertex

Every vertex of a blue clique transversal lies in at
least 2^(n−3) red cliques of order n−1 outside the unique
red n-clique. For a fixed transversal all the resulting
families are disjoint.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear
open scoped Classical

variable {W : Type} {C : SimpleGraph W} {n d k : ℕ}
  {S T U J K X Y Z D P Q : Finset W} {v w x y a b : W}

variable (h : State C S n)
include h

variable [Fintype W]

theorem State.through (z : Transversal C (S \ low C S n) n Z) (j : v ∈ Z) :
    2^(n-3) ≤ #((sets C (S \ low C S n) (n-1)).filter fun B => v ∈ B) := by
  have p := h.big
  obtain ⟨Y,y,f⟩ := h.omit_point (z.sub j)
  have b := (h.open_neighbours y z (mem_sdiff.mpr ⟨j,f⟩)).1
  rw [show n-2 = n-3+1 by omega] at b
  have i : v ∈ (S \ low C S n) \ Y := mem_sdiff.mpr ⟨z.sub j,f⟩
  have q := (b.count).trans (extend_count _ _ _ _)
  rw [insert_eq_of_mem i,show n-3+1+1 = n-1 by omega] at q
  refine q.trans (card_le_card ?_)
  intro B k
  obtain ⟨l,j⟩ := mem_filter.mp k
  obtain ⟨a,t,c⟩ := mem_sets.mp l
  exact mem_filter.mpr ⟨mem_sets.mpr ⟨a.trans sdiff_subset,t,c⟩,j⟩

theorem State.many :
    (n-1)*2^(n-3) ≤ #(sets C (S \ low C S n) (n-1)) := by
  have p := h.big
  obtain ⟨x,j⟩ := card_pos.mp (show 0 < #(low C S n) by rw [h.exact_card];omega)
  let Z := Ear.pool C S (low C S n) x
  have z : Transversal C (S \ low C S n) n Z := h.transversal j
  let F (v : W) := (sets C (S \ low C S n) (n-1)).filter fun B => v ∈ B
  have d : Set.PairwiseDisjoint (Z : Set W) F := by
    intro u i v j a
    refine disjoint_left.mpr (fun B b e => ?_)
    obtain ⟨l,u'⟩ := mem_filter.mp b
    exact (z.clique i j a).2 ((mem_sets.mp l).2.2 u' (mem_filter.mp e).2 a)
  have s : Z.biUnion F ⊆ sets C (S \ low C S n) (n-1) := by
    intro B i
    obtain ⟨v,_,t⟩ := mem_biUnion.mp i
    exact (mem_filter.mp t).1
  refine le_trans ?_ (card_le_card s)
  rw [card_biUnion d]
  have c := sum_le_sum (s := Z) (f := fun _ => 2^(n-3)) (g := fun v => #(F v))
    (fun _ i => h.through z i)
  rwa [sum_const,smul_eq_mul,z.size] at c

#print axioms State.through
#print axioms State.many
end Bounds545.Rigid
