import ErdosGraph3.EvenCircuitClones
import Mathlib.Data.Finset.Sort

/-!
# Propagation between selected positions on a cycle

Propagate a predicate by one step at a time. There are two
cases depending on whether the interval crosses position zero.
-/

noncomputable section
namespace Bounds572.Clique
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n t q : ℕ}

variable [NeZero n] {C : Fin n → Prop} {i j : Fin n}

lemma pass (b : i ≤ j) (u : C i)
    (s : ∀ a : Fin n, i ≤ a → a < j → C a → C (a+1)) : C j := by
  have h : ∀ a : Fin n, i ≤ a → a ≤ j → C a := by
    intro a l r
    obtain ⟨x,v⟩ := a
    change i.val ≤ x at l
    induction x, l using Nat.le_induction with
    | base => exact u
    | succ x l ih =>
      let b : Fin n := ⟨x,by omega⟩
      have e : b+1 = ⟨x+1,v⟩ := Fin.ext (inc_lt v)
      change x+1 ≤ j.val at r
      rw [← e]
      exact s b l (show x < j.val by omega) (ih b.isLt (show x ≤ j.val by omega))
  exact h j b le_rfl

lemma wrap (h : i.val+1 = n) : i+1 = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have e : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
  rw [e,inc_last]

lemma forward (b : i < j) (u : C (i+1))
    (s : ∀ a : Fin n, i < a → a < j → C a → C (a+1)) : C j := by
  have e := inc_lt (i := i) (show i.val + 1 < n by omega)
  apply pass (by omega : i+1 ≤ j) u
  exact fun a h => s a (by omega)

lemma across (u : C (i+1))
    (s : ∀ a : Fin n, i < a ∨ a < j → C a → C (a+1)) : C j := by
  have z : C 0 := by
    let d : Fin n := ⟨n-1,by have := NeZero.ne n; omega⟩
    have dd : d.val = n-1 := rfl
    by_cases e : i < d
    · have g : C d := forward e u (fun a b _ => s a (.inl b))
      have w := s d (.inl e) g
      rwa [wrap (show d.val + 1 = n by omega)] at w
    rwa [wrap (show i.val+1 = n by omega)] at u
  exact pass (Fin.zero_le _) z (fun a _ b => s a (.inr b))

#print axioms pass
#print axioms wrap
#print axioms forward
#print axioms across
end Bounds572.Clique
