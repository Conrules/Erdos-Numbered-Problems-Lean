import ErdosGraph3.TriangleUniversalGlue

/-!
# Triangle-free attachments

Independent neighbourhoods and disjoint contacts along
exterior edges are enough to prevent all mixed triangles.
They also suffice for arbitrarily large neighbourhoods.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {C : SimpleGraph U}
  {X A B I : Finset V} {Y P : Finset W} {S T : Finset U} {J : Finset (V ⊕ U)}
  {x y : V} {v w : W} {a b : U} {F : Finset V → Finset W} {N : U → Finset V}
  {k : ℕ}

structure Compatible (G : SimpleGraph V) (X : Finset V) (C : SimpleGraph U)
    (S : Finset U) (N : U → Finset V) : Prop where
  inside : Limited G X 2
  outside : Limited C S 2
  sub : ∀ a ∈ S, N a ⊆ X
  stable : ∀ a ∈ S, Gᶜ.IsClique (↑(N a) : Set V)
  apart : ∀ a ∈ S, ∀ b ∈ S, C.Adj a b → Disjoint (N a) (N b)

theorem Compatible.triangle_free (h : Compatible G X C S N) :
    Limited (glue G C N) (X.disjSum S) 2 := by
  intro J i t
  have s := J.card_toLeft_add_card_toRight
  have a : G.IsClique (J.toLeft : Set V) :=
    fun _ x _ y e => t (mem_toLeft.mp x) (mem_toLeft.mp y) (by simpa using e)
  have b : C.IsClique (J.toRight : Set U) :=
    fun _ x _ y e => t (mem_toRight.mp x) (mem_toRight.mp y) (by simpa using e)
  have k := h.inside (left i) a
  have l := h.outside (right i) b
  rcases J.toLeft.eq_empty_or_nonempty with e|⟨x,j⟩
  · rw [e,card_empty] at s;omega
  rcases J.toRight.eq_empty_or_nonempty with e|⟨u,m⟩
  · rw [e,card_empty] at s;omega
  have cross (y) (g : y ∈ J.toLeft) (w) (z : w ∈ J.toRight) : y ∈ N w :=
    t (mem_toLeft.mp g) (mem_toRight.mp z) (by simp)
  have p : #J.toLeft ≤ 1 := by
    apply card_le_one.mpr
    intro y g z q
    by_contra e
    exact (h.stable u (right i m) (cross y g u m) (cross z q u m) e).2 (a g q e)
  have q : #J.toRight ≤ 1 := by
    apply card_le_one.mpr
    intro y g z q
    by_contra e
    exact disjoint_left.mp (h.apart y (right i g) z (right i q) (b g q e))
      (cross x j y g) (cross x j z q)
  omega

#print axioms Compatible.triangle_free
end Bounds544.Interface
