import ErdosGraph3.CliqueEarAttach

/-!
# Consequences of a missing ear or triangle

Minimum degree allows the rest of the forest to be
placed. Therefore the required two internal vertices
cannot form an edge outside any clique of the core size.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


def Dry (C : SimpleGraph W) (S X : Finset W) (same : Bool) :=
  ∀ v₁ ∈ X, ∀ v₂ ∈ X, (v₁ = v₂ ↔ same = true) →
    ∀ p₁ ∈ S \ X, ∀ p₂ ∈ S \ X, C.Adj v₁ p₁ → C.Adj v₂ p₂ → ¬C.Adj p₁ p₂

structure Failure (n : ℕ) (G : SimpleGraph V) (A B : Finset V)
    (C : SimpleGraph W) (S : Finset W) (same : Bool) : Prop extends Model G A B same where
  size : #A ≤ n
  absent : ¬Lands G (A ∪ B) C S
  other : Limited Cᶜ S (2*n)

lemma Failure.restrict (h : Failure n G A B C S b₀) (j : T ⊆ S) :
    Failure n G A B C T b₀ :=
  ⟨h.toModel,h.size,fun b => h.absent (b.mono Subset.rfl j),h.other.restrict j⟩

lemma Failure.dry (h : Failure n G A B C S b₀) (p : Plenty C S (#A+#B))
    (i : X ⊆ S) (c : C.IsClique (X : Set W)) (s : #A ≤ #X) : Dry C S X b₀ := by
  intro v₁ j v₂ k l p₁ u p₂ v a b q
  obtain ⟨x,y,r₁,r₂,e⟩ := h.pair
  have t := e.attach h.apart i c s j k l u v a b q
  have o := card_erase_add_one e.left
  have m := card_erase_add_one (mem_erase.mpr ⟨e.diff.symm,e.right⟩)
  have f : Disjoint (insert x (insert y A)) ((B.erase x).erase y) := by
    rw [disjoint_insert_left,disjoint_insert_left]
    exact ⟨fun g => notMem_erase _ _ (mem_erase.mp g).2,notMem_erase _ _,
      h.apart.mono_right ((erase_subset _ _).trans (erase_subset _ _))⟩
  have z := e.grows.place f p (by
    have := card_insert_le x (insert y A)
    have := card_insert_le y A
    omega) t
  rw [insert_union,insert_union,←union_insert,←union_insert,
    insert_erase (mem_erase.mpr ⟨e.diff.symm,e.right⟩),insert_erase e.left] at z
  exact h.absent z

#print axioms Failure.restrict
#print axioms Failure.dry
end Bounds545.Ear
