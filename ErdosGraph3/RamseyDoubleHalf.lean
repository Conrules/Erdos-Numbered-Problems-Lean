import ErdosGraph3.RamseyDoubleBounds

/-!
# Both colours above half the extremal order

In any extremal two-colouring avoiding homogeneous k-sets,
every subset with more than half the vertices contains a
homogeneous (k−1)-set in each colour. This holds in particular
for triples in Erdős 564.
-/

noncomputable section
namespace Bounds562.Step.Two
open Finset Bounds86 Bounds564.Cube Shape
open scoped Classical

variable {α β : Type} {k m n r i j s t : ℕ} {z : Bool}
  {c : Finset α → Bool} {d : Finset β → Bool} {S : Finset (α ⊕ β)}

theorem nearby (q : r < k) (h : ∀ b, Avoid c r k b)
    (D : Finset α) (x : Ramsey r (k-1) k ≤ #D) (b : Bool) :
    ∃ E ⊆ D, #E + 1 = k ∧ MonoOn r c E b := by
  cases b
  · rw [swap] at x
    rcases mono_extract D x c with ⟨S,_,e,g⟩|⟨S,u,e,g⟩
    · exact False.elim (h _ _ e g)
    exact ⟨S,u,by omega,g⟩
  rcases mono_extract D x c with ⟨S,u,e,g⟩|⟨S,_,e,g⟩
  · exact ⟨S,u,by omega,g⟩
  exact False.elim (h _ _ e g)

theorem half (p : 3 ≤ r) (q : r < k) (h : ∀ b, Avoid c r k b)
    (D : Finset α) (x : R r k - 1 < 2 * #D) (b : Bool) :
    ∃ E ⊆ D, #E + 1 = k ∧ MonoOn r c E b :=
  nearby q h D (by have := double p q; omega) b

theorem transversal [Fintype α] (w : Fintype.card α + 1 = R r k)
    (p : 3 ≤ r) (q : r < k) (h : ∀ b, Avoid c r k b)
    (D : Finset α) (b : Bool)
    (s : ∀ E, #E + 1 = k → MonoOn r c E b → ¬Disjoint E D) :
    Fintype.card α ≤ 2 * #D := by
  by_contra! x
  obtain ⟨E,u,j,v⟩ := half p q h Dᶜ (by rw [card_compl]; omega) b
  exact s E j v (disjoint_left.mpr fun _ a t => (mem_compl.mp (u a)) t)

#print axioms nearby
#print axioms half
#print axioms transversal
end Bounds562.Step.Two
