import ErdosGraph3.EvenBridgePair

/-!
# Doubling one side of a parabola packing

Take two copies of each line. In a six-cycle the three
line positions would have to project to the same line,
which has only two available copies. This permits split
ratios ranging from 1:1 to 1:2.
-/

noncomputable section
namespace Bounds555.Bridge
open Finset SimpleGraph Bounds572
open Function (Injective Embedding)
open scoped Classical

variable {a b k m n p q r s B N : ℕ} {x y z : ℝ}

variable {V W C : Type}

theorem shrink [Fintype V] [Fintype W] (g : Packing 3 V W C)
    (x : a < Fintype.card V) (y : b < 2*Fintype.card W) :
    Paint 3 (Fin (a+1)) (Fin (b+1)) C := by
  obtain ⟨f,h⟩ := g
  obtain ⟨i⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (a+1)) ≤ Fintype.card V by rw [Fintype.card_fin]; exact x)
  obtain ⟨j⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (b+1)) ≤ Fintype.card (W × Fin 2) by
      simp only [Fintype.card_prod,Fintype.card_fin];omega)
  refine ⟨fun a b => f (i a) (j b).1,?_⟩
  intro c l
  obtain ⟨p,u,w,r,s⟩ := positions l
  have e := h c (p := i ∘ p) (l := fun a => (j (u a)).1) w (i.injective.comp r)
  have t : Injective (fun a => (j (u a)).2) :=
    fun _ _ b => s (j.injective (Prod.ext (e _ _) b))
  have v := Fintype.card_le_of_injective _ t
  simp at v

theorem step (h : IsPrimePow q) (g : a < q^3) (s : a ≤ b) (l : b ≤ 2*a+1)
    (e : Admits 3 (b+1) k) : Admits 3 (a+b+2) (q^2+k) := by
  obtain ⟨F,_,_,u⟩ := field_of_size h
  have v : Fintype.card (F × F × F) = q^3 := by simp [u];ring
  have c := shrink (Parabola.square (F := F)) (a := a) (b := b) (by rwa [v])
    (by rw [v];omega)
  simpa [u,pow_two] using combine c s e
#print axioms shrink
#print axioms step
end Bounds555.Bridge
