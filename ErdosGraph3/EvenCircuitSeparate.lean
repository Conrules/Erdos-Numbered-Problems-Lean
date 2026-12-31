import ErdosGraph3.EvenCircuitDirection

/-!
# A criterion using two prescribed directions

A function constant along two directions and separating
pairs on every other line rules out triangles. The repeated
direction case rules out digons.
-/

noncomputable section
namespace Bounds572
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n s t q : ℕ}

variable {D : Type} {f : P → D → A}

def Separate (B : Type) (f : P → D → A) := ∀ a b : D, ∃ g : P → B,
  ∀ ⦃x y d⦄, Step f x y d → (g x = g y ↔ d = a ∨ d = b)

lemma Separate.two (h : Separate B f) : Reduced f 2 := by
  intro p a c t
  obtain ⟨g,w⟩ := h (a 1) (a 1)
  have b : g (p 1) = g (p 0) := (w (t 1)).mpr (.inl rfl)
  exact ((w (t 0)).mp b.symm).elim (c 0) (c 0)

lemma Separate.three (h : Separate B f) : Reduced f 3 := by
  intro p a c t
  obtain ⟨g,w⟩ := h (a 1) (a 2)
  have b : g (p 1) = g (p 2) := (w (t 1)).mpr (.inl rfl)
  have d : g (p 2) = g (p 0) := (w (t 2)).mpr (.inr rfl)
  exact ((w (t 0)).mp (b.trans d).symm).elim (c 0) (Ne.symm (c 2))

theorem Separate.pack [AddGroup A] (h : Separate B f) :
    Packing 3 P (D × A) A := by
  apply packing (f := f) (by decide)
  intro m _ a b
  rcases (by omega : m = 2 ∨ m = 3) with rfl|rfl
  · exact h.two
  exact h.three

#print axioms Separate.two
#print axioms Separate.three
#print axioms Separate.pack
end Bounds572
