import ErdosGraph3.BurrTailSmall

/-!
# A path of length three with its ends in the core

With two distinct ends the new path is an ear. If the
ends coincide, the new edges form a triangle at one
root. Additional vertices grow one edge at a time.
The hypotheses also allow any of these edges to be absent.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


structure Tie (G : SimpleGraph V) (A B : Finset V) (same : Bool)
    (x y r₁ r₂ : V) : Prop where
  left : x ∈ B
  right : y ∈ B
  diff : x ≠ y
  root : r₁ ∈ A
  endpt : r₂ ∈ A
  kind : r₁ = r₂ ↔ same = true
  head : ∀ z ∈ A, G.Adj x z → z = r₁
  foot : ∀ z ∈ A, G.Adj y z → z = r₂
  grows : Grows G (insert x (insert y A)) ((B.erase x).erase y)

structure Model (G : SimpleGraph V) (A B : Finset V) (same : Bool) : Prop where
  apart : Disjoint A B
  small : #B+1 < #A
  pair : ∃ x y r₁ r₂, Tie G A B same x y r₁ r₂

lemma Tie.drop (h : Tie G A B b₀ x y r₁ r₂) : Grows G (A.erase r₁) B := by
  have z (u : V) (i : u ∈ insert y (A.erase r₁)) (e : G.Adj x u) : u = y := by
    rcases mem_insert.mp i with t|t
    · exact t
    exact ((mem_erase.mp t).1 (h.head _ (mem_erase.mp t).2 e)).elim
  have a : End G (insert y (A.erase r₁)) x :=
    fun _ i _ j e g => (z _ i e).trans (z _ j g).symm
  have v : End G (A.erase r₁) y :=
    fun _ i _ j e g => (h.foot _ (mem_erase.mp i).2 e).trans (h.foot _ (mem_erase.mp j).2 g).symm
  have b := h.grows.mono (insert_subset_insert x (insert_subset_insert y
    (erase_subset r₁ A))) Subset.rfl
  apply Sparse.first (Bridge.end_size.mp v)
  apply Sparse.first (Bridge.end_size.mp a)
  rwa [erase_right_comm]

lemma Model.remove (h : Model G A B b₀) : ∃ x ∈ A, Pattern G (A.erase x) B := by
  obtain ⟨x,y,r₁,r₂,k⟩ := h.pair
  have := card_erase_add_one k.root
  have q := h.small
  exact ⟨r₁,k.root,h.apart.mono_left (erase_subset _ _),by omega,k.drop⟩

#print axioms Tie.drop
#print axioms Model.remove
end Bounds545.Ear
