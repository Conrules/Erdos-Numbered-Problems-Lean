import ErdosGraph3.TreeTripleSplit
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# A comparison theorem for the tree recurrence

It suffices to dominate the height on a single leaf and to check
a scalar inequality for positive integer splits. The two branches
can be combined by taking the smaller of their two bounds.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}

variable {p q s t i l : ℕ}

structure Envelope (w : ℕ → ℕ → ℝ) : Prop where
  leaf : ∀ a b : ℕ, 0 < a → 0 < b → 3 ≤ a+b → 1 ≤ w a b
  fork : ∀ a b i j : ℕ, 0 < i → i < a → 0 < j → j < b →
    min (w i b + w a j) (w (a-i) b + w a (b-j)) ≤ w a b

theorem Fits.bound {w : ℕ → ℕ → ℝ} (g : Fits e c h a b) (q : 3 ≤ a+b)
    (f : Envelope w) : (h:ℝ)+1 ≤ w a b := by
  induction h using Nat.strong_induction_on generalizing a b with
  | h h ih =>
    cases h with
    | zero => simpa using f.leaf a b g.pos.1 g.pos.2 q
    | succ h =>
      obtain ⟨i,j,p,u,t,v,l,r⟩ := g.split
      have side : ∀ x y, 0 < x → 0 < y → Side e c h a b x y →
          ((h+1:ℕ):ℝ)+1 ≤ w x b + w a y := by
        intro x y px py z
        obtain ⟨m,n,s,d,k,g₁,g₂⟩ := z
        have z₁ := ih m (by omega) g₁ (by omega)
        have z₂ := ih n (by omega) g₂ (by omega)
        have l : (h:ℝ) ≤ m+n := by exact_mod_cast k
        rw [Nat.cast_add,Nat.cast_one]
        linarith only [z₁,z₂,l]
      exact le_trans (le_min (side _ _ p t l) (side _ _ (by omega) (by omega) r))
        (f.fork a b i j p u t v)

#print axioms Fits.bound
end Bounds564
