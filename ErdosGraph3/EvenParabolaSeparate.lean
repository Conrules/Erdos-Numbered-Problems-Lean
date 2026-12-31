import ErdosGraph3.EvenParabolaLabels

/-!
# Linear forms separating all other directions

A quadratic with prescribed roots yields a functional
for two affine directions. With one or both directions
at infinity use a linear or constant polynomial.
-/

noncomputable section
namespace Bounds572.Parabola
open Finset SimpleGraph Function
open scoped Classical

variable {F : Type} [Field F] {x y : F × F × F} {d a b : F} {m n t q : ℕ}

lemma finite_pair {d : Option F} (a b : F) (s : Step label x y d) :
    weight a b x = weight a b y ↔ d = some a ∨ d = some b := by
  cases d with
  | none =>
    obtain ⟨p,q,r⟩ := vertical s
    simp [weight,p,q,r]
  | some d =>
    rw [← sub_eq_zero,quadratic s]
    simp [mul_eq_zero,sub_eq_zero,(affine s).1]

lemma mixed_pair {d : Option F} (a : F) (s : Step label x y d) :
    first x a = first y a ↔ d = some a ∨ d = none := by
  cases d with
  | none =>
    obtain ⟨p,q,_⟩ := vertical s
    simp [first,p,q]
  | some d =>
    have e : first x a - first y a = (x.1-y.1)*(d-a) := by
      unfold first
      linear_combination (affine s).2.1
    rw [← sub_eq_zero,e]
    simp [mul_eq_zero,sub_eq_zero,(affine s).1]

theorem separate : Separate F (label (F := F)) := by
  rintro (_|a) (_|b)
  · refine ⟨Prod.fst,?_⟩
    rintro p q (_|d) s
    · exact iff_of_true (vertical s).1 (.inl rfl)
    exact iff_of_false (affine s).1 (by simp)
  · exact ⟨fun p => first p b,fun _ _ _ s => (mixed_pair b s).trans or_comm⟩
  · exact ⟨fun p => first p a,fun _ _ _ s => mixed_pair a s⟩
  exact ⟨weight a b,fun _ _ _ s => finite_pair a b s⟩

lemma reduced (m : ℕ) [NeZero m] (u : 2 ≤ m) (v : m ≤ 3) :
    Reduced (label (F := F)) m := by
  rcases (by omega : m = 2 ∨ m = 3) with rfl|rfl
  · exact separate.two
  exact separate.three

#print axioms finite_pair
#print axioms mixed_pair
#print axioms separate
#print axioms reduced
end Bounds572.Parabola
