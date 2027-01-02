import ErdosGraph3.StarCubicScaling
import ErdosGraph3.StarCubicConsecutive

/-!
# Exact values at nonsquare powers in every doubling interval of indices

For every positive j there is a k in (j,2j+2] for which
q=2^(2k+1) has even integer square root. In particular the
four consecutive Ramsey values recur infinitely often away
from the square powers.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace EvenDegree

theorem odd_power (k : ℕ) : ¬ IsSquare ((2:ℕ)^(2*k+1)) := by
  rintro ⟨a,v⟩
  have d : a ∣ 2^(2*k+1) := ⟨a,v⟩
  obtain ⟨r,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  rw [e,← pow_add] at v
  rcases lt_or_gt_of_ne (by omega : 2*k+1 ≠ r+r) with t|t
  · exact (Nat.pow_lt_pow_right (by decide : 1 < 2) t).ne v
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) t).ne v.symm

theorem odd_window (j : ℕ) :
    ∃ k : ℕ, j < k ∧ k ≤ 2*j+2 ∧ Even (Nat.sqrt (2^(2*k+1))) := by
  have w : Nat.sqrt (2^(2*j+1)) < 2^(j+1) := by
    rw [Nat.sqrt_lt',← pow_mul]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have b : 2*(Nat.sqrt (2^(2*j+1))+1) ≤ 2^(j+2) := by
    rw [show (2:ℕ)^(j+2) = 2*2^(j+1) by rw [pow_succ 2 (j+1),mul_comm]]
    exact Nat.mul_le_mul_left 2 w
  obtain ⟨i,l,h,t⟩ := find_even b
  refine ⟨j+i,by omega,by omega,?_⟩
  rwa [show 2*(j+i)+1 = 2*j+1+i*2 by omega,pow_add,pow_mul]

theorem recurrent (j : ℕ) (p : 0 < j) :
    ∃ k q : ℕ, j < k ∧ k ≤ 2*j+2 ∧ q = 2^(2*k+1) ∧ ¬ IsSquare q ∧
      (∀ r ≤ 3, ramsey ((q-1)^2+r) = (q-1)*q+r+1) ∧
      (∀ i ≤ 4, force4 ((q-1)*q+i) = q) := by
  obtain ⟨k,l,h,e⟩ := odd_window j
  have b : 4 ≤ 2*k+1 := by omega
  exact ⟨k,2^(2*k+1),l,h,rfl,odd_power k,
    fun _ t => (consecutive b rfl e t).1,fun _ t => plateau b rfl e t⟩

end EvenDegree
#print axioms EvenDegree.odd_power
#print axioms EvenDegree.odd_window
#print axioms EvenDegree.recurrent
end Bounds552.Cubic
