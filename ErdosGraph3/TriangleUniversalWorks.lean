import ErdosGraph3.TriangleUniversalConverse

/-!
# Testing substitutions directly on graphs

The condition Universal has no projection requirement.
It only tests that every triangle-free input remains
triangle-free and that the independence number increases
by at most one, for all permitted exteriors. Here we
establish sufficiency of the local Rule.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {C : SimpleGraph U}
  {X A B I : Finset V} {Y P : Finset W} {S T : Finset U} {J : Finset (V ⊕ U)}
  {x y : V} {v w : W} {a b : U} {F : Finset V → Finset W} {N : U → Finset V}
  {k : ℕ}

def Works (G : SimpleGraph V) (X : Finset V) (H : SimpleGraph W)
    (Y : Finset W) (F : Finset V → Finset W) (C : SimpleGraph U)
    (S : Finset U) (N : U → Finset V) : Prop :=
  Limited (glue G C N) (X.disjSum S) 2 →
    Limited (glue H C (F ∘ N)) (Y.disjSum S) 2 ∧
      ∀ k, Limited (glue G C N)ᶜ (X.disjSum S) k →
        Limited (glue H C (F ∘ N))ᶜ (Y.disjSum S) (k+1)

structure Universal (G : SimpleGraph V) (X : Finset V) (H : SimpleGraph W)
    (Y : Finset W) (F : Finset V → Finset W) : Prop where
  old : Limited G X 2
  sub : ∀ ⦃A⦄, Legal G X A → F A ⊆ Y
  test : ∀ {U : Type} (C : SimpleGraph U) (S : Finset U) (N : U → Finset V),
    (∀ u ∈ S, N u ⊆ X ∧ #(N u) ≤ 2) → Works G X H Y F C S N

theorem Rule.works (h : Rule G X H Y F) (p : ∀ u ∈ S, N u ⊆ X ∧ #(N u) ≤ 2) :
    Works G X H Y F C S N := by
  intro a
  have w := compatible a (fun u i => (p u i).1)
  have l (u) (i : u ∈ S) : Legal G X (N u) :=
    ⟨w.sub _ i,w.stable _ i,(p _ i).2⟩
  have t : Compatible H Y C S (F ∘ N) :=
    ⟨h.fresh,w.outside,fun _ i => h.subset (l _ i),
      fun _ i => h.independent (l _ i),fun _ i _ j e =>
        h.separate (l _ i) (l _ j) (w.apart _ i _ j e)⟩
  refine ⟨t.triangle_free,?_⟩
  intro k b J i g
  obtain ⟨r,s,y⟩ := halves g
  obtain ⟨I,j,c,v,f⟩ := h.project (left i) r
  have q : ∀ a ∈ J.toRight, Disjoint I (N a) := by
    intro u o
    refine disjoint_left.mpr fun x z m => ?_
    obtain ⟨w,e,d⟩ := f x z _ (l u (right i o)) m
    exact disjoint_left.mp (y u o) d e
  have u := b (disjSum_mono j (right i)) (combine c s q)
  rw [card_disjSum] at u
  have z := J.card_toLeft_add_card_toRight
  omega

theorem Rule.universal (h : Rule G X H Y F) : Universal G X H Y F :=
  ⟨h.old,h.subset,fun _ _ _ p => h.works p⟩

#print axioms Rule.works
#print axioms Rule.universal
end Bounds544.Interface
