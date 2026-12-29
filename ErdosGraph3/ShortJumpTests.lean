import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum

/-!
# Certifying a finite set of graph construction orders

The check traverses consecutive blocks of trial divisors.
An entire block may be skipped when even its first divisor
exceeds the square root. The recursion depth is logarithmic.
All numerical checks below use kernel reduction.
-/

noncomputable section
namespace Bounds766.Sampling
open scoped Classical

variable {k l n m p r a b : ℕ}

def trial (p : ℕ) : ℕ → ℕ → Bool
  | 0,a => !(p % a == 0)
  | d+1,a =>
      if p < a*a then true
      else trial p d a && trial p d (a+2^d)

lemma trial_sound {d : ℕ} (h : trial p d a = true)
    (u : a ≤ b) (v : b < a + 2^d) (small : b*b ≤ p) : ¬ b ∣ p := by
  induction d generalizing a with
  | zero =>
    have t : b = a := by rw [pow_zero] at v; omega
    subst b
    simp [trial,Nat.dvd_iff_mod_eq_zero] at h ⊢
    exact h
  | succ d ih =>
    have r := (Nat.mul_le_mul u u).trans small
    rw [trial,if_neg (not_lt.mpr r),Bool.and_eq_true] at h
    by_cases s : b < a+2^d
    · exact ih h.1 u s
    rw [pow_succ] at v
    exact ih h.2 (by omega) (by omega)

lemma prime_checked (small : p < 60000000) (lo : 2 ≤ p) (h : trial p 13 2 = true) :
    p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨lo,?_⟩
  intro b u v
  have z : p.sqrt < 8194 := Nat.sqrt_lt.mpr (by omega)
  apply trial_sound h u (by norm_num; omega)
  exact Nat.le_sqrt.mp v

def Covers (a b : ℕ) := ∀ ⦃m : ℕ⦄, a ≤ m → m < b →
  ∃ p : ℕ, p.Prime ∧ m < p ∧ 100*p ≤ 123*m

lemma Covers.append (h : Covers a b) (e : p < 60000000) (l : 2 ≤ p)
    (u : trial p 13 2 = true) (w : 100*p ≤ 123*b) : Covers a p := by
  intro m d t
  rcases lt_or_ge m b with i|i
  · exact h d i
  exact ⟨p,prime_checked e l u,t,w.trans (Nat.mul_le_mul_left _ i)⟩

lemma start (a : ℕ) : Covers a a := fun _ w h => (h.not_ge w).elim

#print axioms prime_checked
#print axioms Covers.append
end Bounds766.Sampling
