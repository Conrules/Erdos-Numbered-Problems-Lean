import ErdosGraph3.RigidForkSplit

/-!
# A local vertex Ramsey condition

In the (n,n−1)-critical restriction every closed red
neighbourhood forces a monochromatic red clique of order
n−2 under every two-colouring of its vertices. For vertices
of a second transversal even the open neighbourhood does.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear
open scoped Classical

variable {W : Type} {C : SimpleGraph W} {n d k : ℕ}
  {S T U J K X Y Z D P Q : Finset W} {v w x y a b : W}

def VertexRamsey (C : SimpleGraph W) (D : Finset W) (k : ℕ) : Prop :=
  ∀ P ⊆ D, ∃ B ⊆ D, C.IsClique (B : Set W) ∧ #B = k ∧ (B ⊆ P ∨ Disjoint P B)

lemma forced (p : 3 ≤ n)
    (f : ∀ P Q : Finset W, P ⊆ D → Q ⊆ D → D ⊆ P ∪ Q →
      Limited C P (n-3) → Limited C Q (n-3) → False) :
    VertexRamsey C D (n-2) := by
  intro P i
  by_cases t : Limited C P (n-3)
  · have y : ¬Limited C (D \ P) (n-3) := by
      apply f _ _ i sdiff_subset _ t
      rw [union_sdiff_of_subset i]
    obtain ⟨B,j,c,r⟩ := block y
    exact ⟨B,j.trans sdiff_subset,c,by omega,Or.inr
      (disjoint_left.mpr fun _ k m => (mem_sdiff.mp (j m)).2 k)⟩
  obtain ⟨B,j,c,r⟩ := block t
  exact ⟨B,j.trans i,c,by omega,Or.inl j⟩

lemma Transversal.avoid (y : Transversal C T n Y) (p : 3 ≤ n) :
    Limited Cᶜ (T \ Y) (n-2) := by
  by_contra! v
  obtain ⟨U,i,c,r⟩ := block v
  obtain ⟨x,j,m⟩ := y.meets U (i.trans sdiff_subset) c (by omega)
  exact (mem_sdiff.mp (i j)).2 m

variable (h : State C S n)
include h

theorem State.two_covers (y : Transversal C (S \ low C S n) n Y)
    (z : Transversal C (S \ low C S n) n Z)
    (i : D ⊆ S \ low C S n)
    (b : Limited Cᶜ (((S \ low C S n) \ (Y ∪ Z)) \ D) (n-3)) :
    VertexRamsey C D (n-2) := by
  have := h.big
  apply Rigid.forced (by omega : 3 ≤ n)
  intro P Q j k m p q
  have a := add_transversal y (by omega) (j.trans i) p
  have d := add_transversal z (by omega) (k.trans i) q
  apply h.refill a d
  apply b.restrict
  intro x l
  have t : x ∈ D → x ∈ P ∪ Q := fun j => m j
  simp only [Finset.mem_sdiff,Finset.mem_union] at t l ⊢
  tauto

theorem State.closed (y : Transversal C (S \ low C S n) n Y)
    (j : v ∈ (S \ low C S n) \ Y) :
    VertexRamsey C (ball C ((S \ low C S n) \ Y) v) (n-2) := by
  have p := h.big
  refine h.two_covers y y (fun _ i => (mem_sdiff.mp (mem_ball.mp i).1).1) ?_
  rw [union_idempotent]
  have a : Limited Cᶜ ((S \ low C S n) \ Y) (n-3+1) := by
    rw [show n-3+1 = n-2 by omega];exact y.avoid (by omega)
  refine a.drop sdiff_subset j (fun _ i => ?_)
  exact Classical.byContradiction fun e => (mem_sdiff.mp i).2 (mem_ball.mpr ⟨(mem_sdiff.mp i).1,e⟩)

#print axioms forced
#print axioms Transversal.avoid
#print axioms State.two_covers
#print axioms State.closed
end Bounds545.Rigid
