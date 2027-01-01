import ErdosGraph3.RamseySquareJump

/-!
# A hierarchy of monochromatic subsets of extremal colourings

At the cost of j vertices in the desired clique size, every
subset larger than the 2^j-th root of the extremal order must
contain both colours of clique. The corresponding threshold
for a clique of either colour uses a 4^j-th root.
-/

noncomputable section
namespace Bounds562.Step.Square
open Finset Bounds86
open scoped Classical

variable {V I : Type} {f : V → I} {S T U : Finset V} {D : Finset I}
  {k m n r d e l s : ℕ} {i j : I}

variable {c : Finset V → Bool} {b : Bool}

variable {J : Type} {A : Finset I → Bool} {B : Finset J → Bool}
  {X : Finset (I × J)} {C : Finset (I × J) → Bool}

theorem amplify (p : 5 ≤ r) (x : r ≤ k) (y : (r-2)^2 < m) (j : ℕ) :
    (Ramsey r k m - 1)^(2^j) ≤ Ramsey r (k+j) m - 1 := by
  induction j with
  | zero => simp
  | succ j a =>
    rw [pow_succ,pow_mul,←Nat.add_assoc]
    exact (Nat.pow_le_pow_left a 2).trans (square p (by omega) y)

theorem both (p : 5 ≤ r) (x : r ≤ k) (w : (r-2)^2 < k+n)
    (h : ∀ b, Avoid c r (k+n) b) (S : Finset V)
    (v : R r (k+n) - 1 < (#S)^(2^n)) (b : Bool) :
    ∃ E ⊆ S, #E = k ∧ MonoOn r c E b := by
  have a := amplify p x w n
  rw [diagonal] at a
  have y : Ramsey r k (k+n) ≤ #S := by
    by_contra! o
    exact v.not_ge ((Nat.pow_le_pow_left (by omega) _).trans a)
  cases b
  · rw [Two.swap] at y
    rcases Two.mono_extract S y c with ⟨E,_,e,u⟩|t
    · exact False.elim (h _ E e u)
    exact t
  exact (Two.mono_extract S y c).resolve_right fun ⟨E,_,e,u⟩ => h _ E e u

theorem either (p : 5 ≤ r) (w : (r-2)^2 < k) (S : Finset V)
    (v : R r (k+n) - 1 < (#S)^(4^n)) (c : Finset V → Bool) :
    ∃ E ⊆ S, #E = k ∧ ∃ b, MonoOn r c E b := by
  apply extract S _ c
  by_contra! o
  exact v.not_ge ((Nat.pow_le_pow_left (by omega : #S ≤ R r k - 1) _).trans (iterate p w n))

#print axioms amplify
#print axioms both
#print axioms either
end Bounds562.Step.Square
