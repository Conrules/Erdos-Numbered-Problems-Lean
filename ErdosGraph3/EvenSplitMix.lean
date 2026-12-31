import ErdosGraph3.EvenRamseyNumber
import ErdosGraph3.EvenCircuitStart

/-!
# Combining two palettes across a partition

One palette handles pairs in different classes. A cycle in
the other palette must stay in a single class, so the same
inside palette can be reused in every class.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

variable [NeZero d]

structure Across (d : ℕ) [NeZero d] (a : V → A) (f : V → V → C) : Prop where
  symm : ∀ ⦃x y⦄, a x ≠ a y → f x y = f y x
  avoid : ∀ ⦃p : Fin (2*d) → V⦄, Injective p →
    (∀ i, a (p i) ≠ a (p (i+1))) → ∀ c, (∀ i, f (p i) (p (i+1)) = c) → False

def mix (a : V → A) (f : V → V → C) (g : V → V → D) (x y : V) : C ⊕ D :=
  if a x = a y then .inr (g x y) else .inl (f x y)

variable {a : V → A} {f : V → V → C} {g : V → V → D}

lemma Across.outside (h : Across d a f) {p : Fin (2*d) → V} (u : Injective p) (c : C)
    (e : ∀ i, mix a f g (p i) (p (i+1)) = .inl c) : False := by
  have r (i) : a (p i) ≠ a (p (i+1)) ∧ f (p i) (p (i+1)) = c := by
    have t := e i
    unfold mix at t
    split at t
    · contradiction
    exact ⟨by assumption,Sum.inl.inj t⟩
  exact h.avoid u (fun i => (r i).1) c (fun i => (r i).2)

lemma inside {p : Fin (2*d) → V} {c : D}
    (e : ∀ i, mix a f g (p i) (p (i+1)) = .inr c) :
    (∀ i, a (p i) = a (p 0)) ∧ (∀ i, g (p i) (p (i+1)) = c) := by
  have r (i) : a (p i) = a (p (i+1)) ∧ g (p i) (p (i+1)) = c := by
    have t := e i
    unfold mix at t
    split at t
    · exact ⟨by assumption,Sum.inr.inj t⟩
    contradiction
  refine ⟨?_,fun i => (r i).2⟩
  exact Bounds572.induction (fun i => a (p i) = a (p 0)) rfl
    (fun i h => (r i).1.symm.trans h)

theorem Across.combine (h : Across d a f)
    (s : ∀ x y, a x = a y → g x y = g y x)
    (b : ∀ p : Fin (2*d) → V, Injective p → (∀ i, a (p i) = a (p 0)) →
      ∀ c, (∀ i, g (p i) (p (i+1)) = c) → False) :
    Good d (mix a f g) := by
  constructor
  · intro x y
    by_cases e : a x = a y
    · simp only [mix,if_pos e,if_pos e.symm,s x y e]
    simp only [mix,if_neg e,if_neg (Ne.symm e),h.symm e]
  rintro p u (c|c) e
  · exact h.outside u c e
  exact b p u (inside e).1 c (inside e).2

#print axioms Across.outside
#print axioms inside
#print axioms Across.combine
end Bounds555
