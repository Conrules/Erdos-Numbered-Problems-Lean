import ErdosGraph3.StarCubicBinary
import Mathlib.Data.Nat.Sqrt

/-!
# A bound on consecutive odd integer square roots under scaling

If all the next integer parts are odd, their successors
double at each step. Scaling up the strict integer gap at
the original upper square then gives a contradiction once
the scale reaches twice the original successor.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace EvenDegree

variable {n r : ℕ}

lemma successor (o : ¬ Even (4*n).sqrt) : (4*n).sqrt+1 = 2*(n.sqrt+1) := by
  have a : 2*n.sqrt ≤ (4*n).sqrt := Nat.le_sqrt'.mpr (by nlinarith [Nat.sqrt_le' n])
  have b : (4*n).sqrt < 2*(n.sqrt+1) := Nat.sqrt_lt'.mpr (by
    nlinarith [Nat.sqrt_lt'.mp (Nat.lt_succ_self n.sqrt)])
  have c : (4*n).sqrt ≠ 2*n.sqrt := fun e => o ⟨n.sqrt,by rw [e,two_mul]⟩
  omega

lemma no_even (w : ∀ i, 1 ≤ i → i ≤ r → ¬ Even (n*(2^i)^2).sqrt) :
    (n*(2^r)^2).sqrt+1 = 2^r*(n.sqrt+1) := by
  induction r with
  | zero => simp
  | succ k ih =>
    have v := w (k+1) (by omega) le_rfl
    have e : n*(2^(k+1))^2 = 4*(n*(2^k)^2) := by rw [pow_succ]; ring
    rw [e] at v
    rw [e,successor v,ih (fun i a b => w i a (by omega)),pow_succ]
    ring

theorem find_even (b : 2*(n.sqrt+1) ≤ 2^r) :
    ∃ i, 1 ≤ i ∧ i ≤ r ∧ Even (n*(2^i)^2).sqrt := by
  by_contra! w
  have e := no_even w
  have h := Nat.sqrt_lt'.mp (Nat.lt_succ_self n.sqrt)
  have t : (n+1)*(2^r)^2 ≤ (n.sqrt+1)^2*(2^r)^2 :=
    Nat.mul_le_mul_right _ h
  rw [mul_comm ((n.sqrt+1)^2),← mul_pow,← e] at t
  have u := Nat.sqrt_le' (n*(2^r)^2)
  have p := Nat.mul_le_mul_left (2^r) b
  rw [mul_left_comm,← e] at p
  nlinarith only [t,u,p]

end EvenDegree
#print axioms EvenDegree.successor
#print axioms EvenDegree.find_even
end Bounds552.Cubic
