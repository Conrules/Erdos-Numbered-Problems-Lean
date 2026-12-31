import ErdosGraph3.EvenSplitMix

/-!
# Reusing one colouring on every fibre

A coordinate injective within each part suffices. Applied
to a product, a construction between parts has only the cost
of one further colouring of the second factor.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

variable [NeZero d]

variable {a : V → A} {f : V → V → C} {g : W → W → D}

theorem Across.fill (h : Across d a f) (u : Good d g)
    {z : V → W} (e : ∀ x y, a x = a y → z x = z y → x = y) :
    Good d (mix a f (fun x y => g (z x) (z y))) := by
  refine h.combine (fun _ _ _ => u.symm _ _) ?_
  intro p i b c y
  have t : Injective (z ∘ p) := by
    intro l r w
    exact i (e _ _ ((b l).trans (b r).symm) w)
  exact u.avoid t c y

theorem Across.bound [Fintype V] [Fintype C] [Fintype W] (h : Across d a f)
    {z : V → W} (e : ∀ x y, a x = a y → z x = z y → x = y)
    (u : Admits d (Fintype.card W) k) :
    Admits d (Fintype.card V) (Fintype.card C + k) := by
  obtain ⟨g,t⟩ := u
  have b := h.fill (t.pull (Fintype.equivFin W).injective) e
  exact b.bound le_rfl (by simp)

theorem Across.product [Fintype A] [Fintype W] [Fintype C] {f : A × W → A × W → C}
    (h : Across d Prod.fst f) (u : Admits d (Fintype.card W) k) :
    Admits d (Fintype.card A * Fintype.card W) (Fintype.card C + k) := by
  rw [← Fintype.card_prod]
  exact h.bound (z := Prod.snd) (fun _ _ a b => Prod.ext a b) u

#print axioms Across.fill
#print axioms Across.bound
#print axioms Across.product
end Bounds555
