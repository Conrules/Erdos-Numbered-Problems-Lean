import ErdosGraph3.TriangleInterfaceGain

/-!
# A piece and its exterior

Keep an arbitrary finite exterior graph. The attachment
function assigns the inside neighbours of each exterior
vertex. Independent sets split into compatible independent
sets on the two pieces.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {C : SimpleGraph U}
  {X A B I : Finset V} {Y P : Finset W} {S T : Finset U} {J : Finset (V ⊕ U)}
  {x y : V} {v w : W} {a b : U} {F : Finset V → Finset W} {N : U → Finset V}
  {k : ℕ}

def glue (G : SimpleGraph V) (C : SimpleGraph U) (N : U → Finset V) :
    SimpleGraph (V ⊕ U) where
  Adj u v := match u,v with
    | .inl x,.inl y => G.Adj x y
    | .inr x,.inr y => C.Adj x y
    | .inl x,.inr y => x ∈ N y
    | .inr x,.inl y => y ∈ N x
  symm := ⟨by
    rintro (x|x) (y|y) t
    · exact G.adj_symm t
    · exact t
    · exact t
    exact C.adj_symm t⟩
  loopless := ⟨by rintro (x|x);exact G.irrefl;exact C.irrefl⟩

lemma left (i : J ⊆ X.disjSum S) : J.toLeft ⊆ X :=
  fun _ j => inl_mem_disjSum.mp (i (mem_toLeft.mp j))

lemma right (i : J ⊆ X.disjSum S) : J.toRight ⊆ S :=
  fun _ j => inr_mem_disjSum.mp (i (mem_toRight.mp j))

lemma halves (g : (glue G C N)ᶜ.IsClique (J : Set (V ⊕ U))) :
    Gᶜ.IsClique (J.toLeft : Set V) ∧ Cᶜ.IsClique (J.toRight : Set U) ∧
      ∀ a ∈ J.toRight, Disjoint J.toLeft (N a) := by
  refine ⟨fun _ i _ j e => ⟨e,(g (mem_toLeft.mp i) (mem_toLeft.mp j)
    (by simpa using e)).2⟩,fun _ i _ j e => ⟨e,(g (mem_toRight.mp i)
    (mem_toRight.mp j) (by simpa using e)).2⟩,?_⟩
  intro a i
  exact disjoint_left.mpr fun _ j => (g (mem_toLeft.mp j) (mem_toRight.mp i) (by simp)).2

lemma combine (p : Gᶜ.IsClique (I : Set V)) (q : Cᶜ.IsClique (T : Set U))
    (d : ∀ a ∈ T, Disjoint I (N a)) :
    (glue G C N)ᶜ.IsClique (↑(I.disjSum T) : Set (V ⊕ U)) := by
  rintro (x|x) i (y|y) j e
  · exact ⟨e,(p (inl_mem_disjSum.mp i) (inl_mem_disjSum.mp j) (by simpa using e)).2⟩
  · exact ⟨e,disjoint_left.mp (d _ (inr_mem_disjSum.mp j)) (inl_mem_disjSum.mp i)⟩
  · exact ⟨e,disjoint_left.mp (d _ (inr_mem_disjSum.mp i)) (inl_mem_disjSum.mp j)⟩
  exact ⟨e,(q (inr_mem_disjSum.mp i) (inr_mem_disjSum.mp j) (by simpa using e)).2⟩

#print axioms left
#print axioms right
#print axioms halves
#print axioms combine
end Bounds544.Interface
