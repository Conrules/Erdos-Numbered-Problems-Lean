import ErdosGraph3.EvenCircuitWheel

/-!
# Starting a circuit on the point side

Rotate the cyclic sequence by at most one position and
propagate the two types of vertices along the cycle.
-/

noncomputable section
namespace Bounds572
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n s t q : ℕ}

def cross (R : P → L → Prop) : P ⊕ L → P ⊕ L → Prop
  | .inl x, .inr l => R x l
  | .inr l, .inl x => R x l
  | _, _ => False

def graph (R : P → L → Prop) : SimpleGraph (P ⊕ L) where
  Adj := cross R
  symm := by constructor; rintro (x|x) (y|y) e <;> exact e
  loopless := by constructor; rintro (x|x) <;> exact id

lemma start [NeZero n] (u : 2 ≤ n) (h : cycleGraph n ⊑ graph R) :
    ∃ v : Fin n → P ⊕ L, Injective v ∧ Wheel (graph R) v ∧ ∃ x, v 0 = .inl x := by
  obtain ⟨v,i,j⟩ := wheel u h
  cases e : v 0 with
  | inl x => exact ⟨v,i,j,x,e⟩
  | inr l =>
    have b := j 0
    rw [zero_add,e] at b
    cases w : v 1 with
    | inl x =>
      refine ⟨fun a => v (1+a),fun _ _ z => add_left_cancel (i z),?_,x,by simpa using w⟩
      intro a
      simpa only [add_assoc] using j (1+a)
    | inr _ => rw [w] at b; exact False.elim b

lemma follows [NeZero n] {v : Fin n → P ⊕ L} (g : Wheel (graph R) v)
    {i : Fin n} (a : ∃ x, v i = .inl x) : ∃ l, v (i+1) = .inr l := by
  obtain ⟨x,b⟩ := a
  have c := g i
  rw [b] at c
  cases e : v (i+1) with
  | inr l => exact ⟨l,rfl⟩
  | inl _ => rw [e] at c; exact False.elim c

lemma induction [NeZero k] (f : Fin k → Prop) (h : f 0)
    (t : ∀ i, f i → f (i+1)) : ∀ i, f i := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  intro i
  induction i using Fin.induction with
  | zero => exact h
  | succ i h =>
    have a : i.succ = i.castSucc+1 := by
      apply Fin.ext
      rw [Fin.val_succ,inc_lt (show i.castSucc.val + 1 < m + 1 by simp),Fin.val_castSucc]
    rw [a]
    exact t _ h

#print axioms start
#print axioms follows
#print axioms induction
end Bounds572
