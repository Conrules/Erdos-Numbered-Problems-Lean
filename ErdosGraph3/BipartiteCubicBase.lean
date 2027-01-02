import ErdosGraph3.BipartiteMomentNumber
import ErdosGraph3.BipartitePaletteRecursion

/-!
# Symmetric covers with no monochromatic three-by-three rectangles

The diagonal is included so that the covers can also be
used inside individual classes of larger constructions.
-/

noncomputable section
namespace Bounds558.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {U V W I J : Type} {n m k r t s q d p : ℕ} {C : I → V → V → Prop}

/-- A symmetric cover including the diagonal. Rows are distinct
from other rows, columns from other columns. They may overlap. -/
structure Scheme (C : I → V → V → Prop) : Prop where
  flip : ∀ i x y, C i x y → C i y x
  full : ∀ x y, ∃ i, C i x y
  free : ∀ i (f g : Fin 3 → V), Function.Injective f → Function.Injective g →
    (∀ j l, C i (f j) (g l)) → False

def Admits (n k : ℕ) := ∃ C : Fin k → Fin n → Fin n → Prop, Scheme C

theorem Scheme.lift (h : Scheme C) (e : U ↪ V) (b : I ↪ J) :
    Scheme (fun j x y => ∃ i, b i = j ∧ C i (e x) (e y)) := by
  constructor
  · rintro j x y ⟨i,rfl,u⟩
    exact ⟨i,rfl,h.flip _ _ _ u⟩
  · intro x y
    obtain ⟨i,w⟩ := h.full (e x) (e y)
    exact ⟨_,i,rfl,w⟩
  intro j f g l r w
  obtain ⟨i,d,_⟩ := w 0 0
  apply h.free i (e ∘ f) (e ∘ g) (e.injective.comp l) (e.injective.comp r)
  intro a b'
  obtain ⟨i',d',z⟩ := w a b'
  rwa [b.injective (d'.trans d.symm)] at z

theorem Scheme.admits [Fintype V] [Fintype I] (h : Scheme C) (a : n ≤ Fintype.card V)
    (b : Fintype.card I ≤ k) : Admits n k := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card V by simpa using a)
  obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin k) by simpa using b)
  exact ⟨_,h.lift e d⟩

theorem Admits.shrink (h : Admits n k) (a : m ≤ n) (b : k ≤ r) : Admits m r := by
  obtain ⟨_,z⟩ := h
  exact ⟨_,z.lift (Fin.castLEEmb a) (Fin.castLEEmb b)⟩

#print axioms Scheme.lift
#print axioms Scheme.admits
#print axioms Admits.shrink
end Bounds558.Cubic
