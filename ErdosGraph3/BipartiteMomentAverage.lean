import ErdosGraph3.BipartiteUpper
import Mathlib.Algebra.Order.Chebyshev

/-!
# A factorial moment bound across the colours

The falling factorial of the colour degree varies monotonically
with that degree. Chebyshev's sum inequality therefore
advances the moment by one. All quantities stay integral.
-/

noncomputable section
namespace Bounds558.Moment
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {n k r t s a b m j p q d : ℕ}
  {f : Fin k → ℕ}

def mass (f : Fin k → ℕ) (j : ℕ) := ∑ i, (f i).descFactorial j

def spaced (m k : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (m-k*i)*spaced m k i

lemma split (d j : ℕ) :
    d*d.descFactorial j = d.descFactorial (j+1) + j*d.descFactorial j := by
  rw [Nat.descFactorial_succ]
  rcases le_or_gt j d with h|h
  · rw [← add_mul,Nat.sub_add_cancel h]
  simp [Nat.descFactorial_of_lt h]

lemma advance (e : ∑ i, f i = m) (j : ℕ) :
    (m-k*j)*mass f j ≤ k*mass f (j+1) := by
  have v : Monovary (fun i => (f i).descFactorial j) f :=
    fun _ _ l => Nat.descFactorial_le _ l.le
  have g := v.sum_mul_sum_le_card_mul_sum
  have i (l : Fin k) : (f l).descFactorial j * f l =
      (f l).descFactorial (j+1) + j*(f l).descFactorial j := by
    rw [mul_comm,split]
  simp only [i,e,Fintype.card_fin,Nat.cast_id,sum_add_distrib,← Finset.mul_sum] at g
  change mass f j * m ≤ k * (mass f (j+1) + j*mass f j) at g
  rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
  linarith only [g]

theorem average (e : ∑ i, f i = m) (s : ℕ) : k * spaced m k s ≤ k^s * mass f s := by
  induction s with
  | zero => simp [mass,spaced]
  | succ s ih =>
    rw [spaced,pow_succ]
    linarith only [Nat.mul_le_mul_left (m-k*s) ih,
      Nat.mul_le_mul_left (k^s) (advance e s)]

#print axioms split
#print axioms advance
#print axioms average
end Bounds558.Moment
