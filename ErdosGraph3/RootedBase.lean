import ErdosGraph3.ColexPivot

/-!
# Forests attached to a Ramsey core

Grows G A B means that B can be added to A one vertex
at a time, with at most one earlier neighbour at each
addition. Equivalently, every nonempty remaining set has
a vertex that can be removed last. A has arbitrary edges.
The graph on B can include separate tree components.
-/

noncomputable section
namespace Bounds545.Forest
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {k m n f a b d h r t N : ℕ} {e : V → W}

def End (G : SimpleGraph V) (D : Finset V) (x : V) :=
  ∀ y ∈ D, ∀ z ∈ D, G.Adj x y → G.Adj x z → y = z

def Grows (G : SimpleGraph V) (A B : Finset V) :=
  ∀ T ⊆ B, T.Nonempty → ∃ x ∈ T, End G (A ∪ T) x

structure Pattern (G : SimpleGraph V) (A B : Finset V) : Prop where
  apart : Disjoint A B
  small : #B < #A
  grows : Grows G A B

lemma End.mono (h : End G D x) (i : P ⊆ D) : End G P x :=
  fun _ j _ l => h _ (i j) _ (i l)

lemma Grows.mono (h : Grows G A B) (u : P ⊆ A) (v : Q ⊆ B) :
    Grows G P Q := by
  intro T l a
  obtain ⟨x,i,e⟩ := h T (l.trans v) a
  exact ⟨x,i,e.mono (union_subset_union u Subset.rfl)⟩

lemma Grows.add (h : Grows G A B) (e : End G (A ∪ B) x) :
    Grows G A (insert x B) := by
  intro T l i
  by_cases c : x ∈ T
  · refine ⟨x,c,?_⟩
    have a {y : V} (j : y ∈ A ∪ T) (v : G.Adj x y) : y ∈ A ∪ B := by
      rcases mem_union.mp j with m|m
      · exact mem_union_left _ m
      exact mem_union_right _ ((mem_insert.mp (l m)).resolve_left v.ne.symm)
    exact fun y j z k r s => e y (a j r) z (a k s) r s
  exact h T (fun _ j => (mem_insert.mp (l j)).resolve_left
    (fun w => c (w ▸ j))) i

#print axioms End.mono
#print axioms Grows.mono
#print axioms Grows.add
end Bounds545.Forest
