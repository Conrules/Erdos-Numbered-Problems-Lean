import ErdosGraph3.RigidForkMany

/-!
# A split of the blue neighbourhood of any root

An exceptional colouring would give an (n,n−1)-critical
colouring in which every three-part cover of the vertices
forces a red (n−2)-clique in the first or second part, or
a blue (n−2)-clique in the third.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear
open scoped Classical

variable {W : Type} {C : SimpleGraph W} {n d k : ℕ}
  {S T U J K X Y Z D P Q : Finset W} {v w x y a b : W}

def ThreeParts (C : SimpleGraph W) (D : Finset W) (n : ℕ) : Prop :=
  ∀ P Q U : Finset W, D ⊆ P ∪ Q ∪ U →
    Has C P (n-2) ∨ Has C Q (n-2) ∨ Has Cᶜ U (n-2)

theorem State.three (h : State C S n) (y : Transversal C (S \ low C S n) n Y) :
    ThreeParts C ((S \ low C S n) \ Y) n := by
  have t := h.big
  have f (P : Finset W) (r : ¬ Has C P (n-2)) : Limited C P (n-3) := by
    by_contra! e
    exact r (by simpa only [Has,show n-3+1 = n-2 by omega] using block e)
  intro P Q U l
  by_cases p : Has C P (n-2)
  · exact Or.inl p
  by_cases q : Has C Q (n-2)
  · exact Or.inr (Or.inl q)
  let D := (S \ low C S n) \ Y
  obtain ⟨B,a,c,r⟩ := h.partition y (inter_subset_left : D ∩ P ⊆ D)
    (inter_subset_left : D ∩ Q ⊆ D) ((f _ p).restrict inter_subset_right)
    ((f _ q).restrict inter_subset_right)
  refine Or.inr (Or.inr ⟨B,fun v i => ?_,c,r⟩)
  obtain ⟨m,k⟩ := mem_sdiff.mp (a i)
  rcases mem_union.mp (l m) with t|t
  · rcases mem_union.mp t with z|z
    · exact (k (mem_union_left _ (mem_inter.mpr ⟨m,z⟩))).elim
    exact (k (mem_union_right _ (mem_inter.mpr ⟨m,z⟩))).elim
  exact t

theorem State.critical_partition (h : State C S n) (i : v ∈ low C S n) :
    ThreeParts C (near Cᶜ S v) n := by
  have w : near Cᶜ S v ⊆ (S \ low C S n) \ Ear.pool C S (low C S n) v := by
    intro x j
    obtain ⟨a,b⟩ := mem_near.mp j
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a,fun t => b.2 (h.red i t b.1)⟩,
      fun t => b.2 (Ear.mem_pool.mp t).2⟩
  have e := h.three (h.transversal i)
  have z : (S \ low C S n) \ Ear.pool C S (low C S n) v ⊆ near Cᶜ S v := by
    intro x j
    obtain ⟨a,b⟩ := mem_sdiff.mp j
    exact mem_near.mpr ⟨(mem_sdiff.mp a).1,fun r => (mem_sdiff.mp a).2 (r ▸ i),
      fun t => b (Ear.mem_pool.mpr ⟨a,t⟩)⟩
  rwa [Subset.antisymm w z]

#print axioms State.three
#print axioms State.critical_partition
end Bounds545.Rigid
