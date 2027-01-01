import ErdosGraph3.RigidForkFolkman

/-!
# Vertex Ramsey graphs in open neighbourhoods

Take any vertex in any one of the clique transversals.
There is another transversal omitting that vertex. Its
open red neighbourhood in the remaining graph forces a
monochromatic clique of size n−2 in every two-colouring,
and neither edge colour has a clique of size n−1 there.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear
open scoped Classical

variable {W : Type} {C : SimpleGraph W} {n d k : ℕ}
  {S T U J K X Y Z D P Q : Finset W} {v w x y a b : W}

variable (h : State C S n)
include h

lemma State.omit_point (i : v ∈ S \ low C S n) :
    ∃ Y, Transversal C (S \ low C S n) n Y ∧ v ∉ Y := by
  have p := h.big
  have r := h.few i
  have s : ¬ low C S n ⊆ near C (low C S n) v := by
    intro m
    have b := (card_le_card m).trans r
    rw [h.exact_card] at b
    omega
  obtain ⟨x,j,t⟩ := not_subset.mp s
  exact ⟨_,h.transversal j,fun a => t (mem_near.mpr ⟨j,(Ear.mem_pool.mp a).2.symm⟩)⟩

theorem State.open_neighbours (y : Transversal C (S \ low C S n) n Y)
    (z : Transversal C (S \ low C S n) n Z) (j : v ∈ Z \ Y) :
    VertexRamsey C (near C ((S \ low C S n) \ Y) v) (n-2) ∧
    Avoid C (near C ((S \ low C S n) \ Y) v) (n-2) (n-2) := by
  have p := h.big
  obtain ⟨r,t⟩ := mem_sdiff.mp j
  have u := z.sub r
  have a : Limited C (S \ low C S n) (n-2+1) := by
    rw [show n-2+1 = n-1 by omega];exact h.rest
  have i : near C ((S \ low C S n) \ Y) v ⊆ (S \ low C S n) \ Y :=
    fun _ k => (mem_near.mp k).1
  refine ⟨h.two_covers y z (i.trans sdiff_subset) ?_,
    a.drop (i.trans sdiff_subset) u (fun _ k => (mem_near.mp k).2),
    (y.avoid (by omega)).restrict i⟩
  have b : Limited Cᶜ ((S \ low C S n) \ Y) (n-3+1) := by
    rw [show n-3+1 = n-2 by omega];exact y.avoid (by omega)
  have e : ((S \ low C S n) \ (Y ∪ Z)) ⊆ (S \ low C S n) \ Y :=
    sdiff_subset_sdiff Subset.rfl subset_union_left
  refine b.drop (sdiff_subset.trans e) (mem_sdiff.mpr ⟨u,t⟩) (fun x m => ?_)
  obtain ⟨q,k⟩ := mem_sdiff.mp m
  have f : x ∉ Z := fun g => (mem_sdiff.mp q).2 (mem_union_right _ g)
  exact ⟨fun d => f (d ▸ r),fun m' => k (mem_near.mpr ⟨e q,m'⟩)⟩

#print axioms State.omit_point
#print axioms State.open_neighbours
end Bounds545.Rigid
