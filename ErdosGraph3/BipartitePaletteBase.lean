import ErdosGraph3.BipartiteTable
import ErdosGraph3.PowerFieldDegree

/-!
# Symmetric arrays with bounded monochromatic intersections

We colour all ordered pairs, including equal entries. This
stronger condition is useful for the recursive construction
for Erdős 558. A colour may be unused.
-/

noncomputable section
namespace Bounds558.Palette
open Finset SimpleGraph Real
open scoped Classical

variable {V W I J : Type} {F : Type} [Field F] {q r t k s p m n N : ℕ}
  {x y : V} {C : V → V → I}

structure Good (C : V → V → I) (t : ℕ) : Prop where
  symm : ∀ x y, C y x = C x y
  sparse : ∀ ⦃x y⦄, x ≠ y → ∀ (i : I) (f : Fin (t+1) → V),
    Function.Injective f → (∀ j, C x (f j) = i) → (∀ j, C y (f j) = i) → False

def Admits (n k t : ℕ) := ∃ C : Fin n → Fin n → Fin k, Good C t

theorem Good.restrict (h : Good C t) (e : W ↪ V) (b : I ↪ J) (a : t ≤ s) :
    Good (fun x y => b (C (e x) (e y))) s := by
  refine ⟨fun x y => congrArg b (h.symm _ _),?_⟩
  intro x y ne i f inj l r
  let d := Fin.castLEEmb (Nat.succ_le_succ a)
  apply h.sparse (e.injective.ne ne) (C (e x) (e (f 0))) (e ∘ f ∘ d)
    (e.injective.comp (inj.comp d.injective))
  · exact fun j => b.injective ((l (d j)).trans (l 0).symm)
  exact fun j => b.injective ((r (d j)).trans (l 0).symm)

theorem Good.admits [Fintype V] [Fintype I] (h : Good C t) (a : n ≤ Fintype.card V)
    (b : Fintype.card I ≤ k) (l : t ≤ s) : Admits n k s := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card V by simpa using a)
  obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin k) by simpa using b)
  exact ⟨_,h.restrict e d l⟩

theorem Admits.shrink (h : Admits n k t) (a : m ≤ n) (b : k ≤ r) (l : t ≤ s) :
    Admits m r s := by
  obtain ⟨_,g⟩ := h
  exact ⟨_,g.restrict (Fin.castLEEmb a) (Fin.castLEEmb b) l⟩

#print axioms Good.restrict
#print axioms Good.admits
#print axioms Admits.shrink
end Bounds558.Palette
