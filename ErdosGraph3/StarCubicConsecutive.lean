import ErdosGraph3.StarCubicBinary
import ErdosGraph3.StarPlateau
import Mathlib.Data.Nat.Sqrt

/-!
# Four consecutive Ramsey values for binary powers

When the integer square root of q=2^k is even and k≥4,
the exact formulas cover all four offsets from zero to
three. The associated minimum-degree function is constant
on five consecutive orders.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace EvenDegree

variable {q k r i N : ℕ}

theorem binary (l : 4 ≤ k) (e : q = 2^k) (a : Even q.sqrt) :
    ramsey ((q-1)^2+3) = (q-1)*q+4 ∧ force4 ((q-1)*q+4) = q := by
  obtain ⟨j,b⟩ := a
  rw [← two_mul] at b
  apply exact_binary (j := j) l e
  · rw [← b]
    exact Nat.sqrt_le' _
  · rw [← b]
    exact Nat.sqrt_lt'.mp (Nat.lt_succ_self _)

theorem exact_four (l : 2 ≤ k) :
    ramsey ((4^k-1)^2+3) = (4^k-1)*4^k+4 ∧ force4 ((4^k-1)*4^k+4) = 4^k := by
  have e : 4^k = 2^(2*k) := by rw [pow_mul]; norm_num
  obtain ⟨j,hj⟩ := Even.pow_of_ne_zero (even_two : Even (2:ℕ)) (by omega : k ≠ 0)
  have u : 4^k = (2*j)^2 := by rw [e,mul_comm 2 k,pow_mul,hj,two_mul]
  exact exact_binary (j := j) (by omega) e u.ge (by nlinarith)

theorem consecutive (l : 4 ≤ k) (e : q = 2^k) (a : Even q.sqrt) (h : r ≤ 3) :
    ramsey ((q-1)^2+r) = (q-1)*q+r+1 ∧ force4 ((q-1)*q+r+1) = q := by
  by_cases b : r ≤ 2
  · exact exact_offsets (by omega) e b
  rw [show r = 3 by omega]
  exact binary l e a

theorem plateau (l : 4 ≤ k) (e : q = 2^k) (a : Even q.sqrt) (h : i ≤ 4) :
    force4 ((q-1)*q+i) = q := by
  by_cases b : i ≤ 3
  · exact threshold_range (by omega) e b
  rw [show i = 4 by omega]
  exact (binary l e a).2

theorem monotone_step (l : 4 ≤ k) (e : q = 2^k) (a : Even q.sqrt)
    (lo : (q-1)*q ≤ N+1) (up : N ≤ (q-1)*q+4) : force4 N ≤ force4 (N+1) := by
  have t : 16 ≤ q := e.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) l
  exact no_drop e (by omega) rfl (by nlinarith [show 1 ≤ q-1 by omega])
    (by omega : 4+1 < q) (fun _ => plateau l e a) lo up

theorem value_3972 : ramsey 3972 = 4036 := (exact_four (k := 3) (by decide)).1

theorem nonsquare_example : ramsey 261124 = 261636 :=
  (exact_binary (k := 9) (q := 512) (j := 11) (by decide) rfl (by decide) (by decide)).1

end EvenDegree
#print axioms EvenDegree.binary
#print axioms EvenDegree.exact_four
#print axioms EvenDegree.consecutive
#print axioms EvenDegree.monotone_step
#print axioms EvenDegree.value_3972
#print axioms EvenDegree.nonsquare_example
end Bounds552.Cubic
