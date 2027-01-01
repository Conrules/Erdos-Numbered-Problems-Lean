import ErdosGraph3.TriangleUniversalCompatible

/-!
# Compatibility is also necessary

Recover the two internal restrictions by embedding each
side. The two mixed restrictions follow from independence
of a single neighbourhood.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {C : SimpleGraph U}
  {X A B I : Finset V} {Y P : Finset W} {S T : Finset U} {J : Finset (V ⊕ U)}
  {x y : V} {v w : W} {a b : U} {F : Finset V → Finset W} {N : U → Finset V}
  {k : ℕ}

lemma compatible (h : Limited (glue G C N) (X.disjSum S) 2) (p : ∀ a ∈ S, N a ⊆ X) :
    Compatible G X C S N := by
  refine ⟨?_,?_,p,?_,?_⟩
  · intro I s c
    let B := I.image (Sum.inl : V → V ⊕ U)
    have q : B ⊆ X.disjSum S := image_subset_iff.mpr fun _ t => inl_mem_disjSum.mpr (s t)
    have a : (glue G C N).IsClique (B : Set (V ⊕ U)) := by
      intro x i y j e
      obtain ⟨v,b,rfl⟩ := mem_image.mp i
      obtain ⟨w,d,rfl⟩ := mem_image.mp j
      exact c b d (by simpa using e)
    simpa only [B,card_image_of_injective _ Sum.inl_injective] using h q a
  · intro T s c
    let B := T.image (Sum.inr : U → V ⊕ U)
    have q : B ⊆ X.disjSum S := image_subset_iff.mpr fun _ t => inr_mem_disjSum.mpr (s t)
    have a : (glue G C N).IsClique (B : Set (V ⊕ U)) := by
      intro x i y j e
      obtain ⟨v,b,rfl⟩ := mem_image.mp i
      obtain ⟨w,d,rfl⟩ := mem_image.mp j
      exact c b d (by simpa using e)
    simpa only [B,card_image_of_injective _ Sum.inr_injective] using h q a
  · intro a i x b y c e
    refine ⟨e,fun g => ?_⟩
    exact Interface.apart h (inr_mem_disjSum.mpr i)
      (inl_mem_disjSum.mpr (p _ i b)) (inl_mem_disjSum.mpr (p _ i c)) b c g
  intro a i b j e
  refine disjoint_left.mpr fun x g t => ?_
  exact Interface.apart h (inl_mem_disjSum.mpr (p _ i g))
    (inr_mem_disjSum.mpr i) (inr_mem_disjSum.mpr j) g t e

#print axioms compatible
end Bounds544.Interface
