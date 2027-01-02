import ErdosGraph3.BipartiteCubicBase

/-!
# Substitution with a fresh palette

Inside each class repeat any smaller symmetric cover.
A rectangle in the added colours would lie in one class.
-/

noncomputable section
namespace Bounds558.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {U V W I J : Type} {n m k r t s q d p : ℕ} {C : I → V → V → Prop}

variable {H : J → U × V → U × V → Prop}

/-- A cover between classes. The within-class pairs will use a separate palette. -/
structure Cross (H : J → U × V → U × V → Prop) : Prop where
  flip : ∀ i x y, H i x y → H i y x
  full : ∀ x y, x.1 ≠ y.1 → ∃ i, H i x y
  free : ∀ i (f g : Fin 3 → U × V), Function.Injective f → Function.Injective g →
    (∀ j l, H i (f j) (g l)) → False

def paste (H : J → U × V → U × V → Prop) (C : I → V → V → Prop) :
    J ⊕ I → U × V → U × V → Prop
  | .inl i, x, y => H i x y
  | .inr i, x, y => x.1 = y.1 ∧ C i x.2 y.2

lemma fibre {f : Fin 3 → U × V} {y : U} (e : Function.Injective f)
    (b : ∀ i, (f i).1 = y) : Function.Injective (fun i => (f i).2) :=
  fun i j w => e (Prod.ext ((b i).trans (b j).symm) w)

theorem Cross.combine (h : Cross H) (p : Scheme C) : Scheme (paste H C) := by
  constructor
  · rintro (i|i) x y w
    · exact h.flip i x y w
    exact ⟨w.1.symm,p.flip _ _ _ w.2⟩
  · intro x y
    by_cases w : x.1 = y.1
    · obtain ⟨i,c⟩ := p.full x.2 y.2
      exact ⟨.inr i,w,c⟩
    obtain ⟨i,c⟩ := h.full _ _ w
    exact ⟨.inl i,c⟩
  rintro (i|i) f g a b w
  · exact h.free i f g a b w
  exact p.free i _ _ (fibre a (fun j => (w j 0).1)) (fibre b (fun j => (w 0 j).1.symm))
    (fun j l => (w j l).2)

theorem Cross.step [Fintype U] [Fintype V] [Fintype J] (h : Cross H)
    (p : Admits (Fintype.card V) s) :
    Admits (Fintype.card U * Fintype.card V) (Fintype.card J + s) := by
  obtain ⟨C,b⟩ := p
  have f := b.lift (Fintype.equivFin V).toEmbedding (Function.Embedding.refl _)
  apply (h.combine f).admits <;> simp

#print axioms Cross.combine
#print axioms Cross.step
end Bounds558.Cubic
