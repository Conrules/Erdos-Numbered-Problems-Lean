import ErdosGraph3.RadoTrack
import ErdosGraph3.RadoTable

/-!
# A uniform explicit upper bound for problem 112

For n ≥ 1 we prove

    20 k(n,3) + 10 ≤ 17 n^2 + 13 n.

In particular k(n,3) ≤ n^2 - n for all n ≥ 10, using the
separately checked bound at 10. The polynomial bound concerns
finite values. The known asymptotic order is n^2 / log n.
-/

namespace Bounds112
open Finset Potential
variable {V : Type} {G : V → V → Prop} {s : Finset V} {k : ℕ}

private theorem finite_range : ∀ j : Fin 200, 20 * table j.val ≤ 17*j.val^2 + 47*j.val := by
  decide +kernel

theorem order_polynomial (G : V → V → Prop) (k : ℕ) : AtMost G k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases a : 200 ≤ k
    · exact large_case a ih
    intro s h
    have b := table_ceiling (j := k) (by omega) G s h
    have c : 20 * table k ≤ 17*k^2 + 47*k := finite_range ⟨k,by omega⟩
    unfold target
    exact_mod_cast (Nat.mul_le_mul_left 20 b).trans c

theorem order_nat (h : Limited G k s) : 20 * #s ≤ 17*k^2 + 47*k := by
  have b := order_polynomial G k s h
  unfold target at b
  exact_mod_cast b

theorem upper_polynomial {n : ℕ} (hn : 1 ≤ n) :
    20 * dirRamsey3 n + 10 ≤ 17*n^2 + 13*n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have c : Ceiling k ((17*k^2 + 47*k)/20) := by
    intro V G s h
    rw [Nat.le_div_iff_mul_le (by decide),mul_comm]
    exact order_nat h
  have r := Ceiling.ramsey c
  have d := Nat.div_mul_le_self (17*k^2 + 47*k) 20
  nlinarith only [r,d]

theorem upper_improvement {n : ℕ} (hn : 10 ≤ n) :
    dirRamsey3 n + n ≤ n^2 := by
  rcases Nat.eq_or_lt_of_le hn with rfl|lt
  · have := upper10
    omega
  · have a := upper_polynomial (show 1 ≤ n by omega)
    have b := Nat.mul_le_mul_left n (show 11 ≤ n by omega)
    nlinarith only [a,b]

#print axioms order_polynomial
#print axioms upper_polynomial
#print axioms upper_improvement
end Bounds112
