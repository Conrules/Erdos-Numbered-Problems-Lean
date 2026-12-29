import ErdosGraph3.WengerCaps

/-!
# A common exponent of four thirds for Erdős 766

Use the Wenger host for the variable lower bound and the theta
pattern with leaves for the fixed upper bound. The two threshold
conditions give a nonempty interval for every order from 8 to 22.
-/

noncomputable section
namespace Bounds766.Wenger
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

open Growth Filter
variable {n m k l t j : ℕ}

theorem wenger_bound (d : Dense k l) (h : 16*100^3 ≤ n) :
    n^4 ≤ 130321*(forcingNumber n k l-1)^3 := by
  obtain ⟨m,t,z,_,u⟩ := Brown.scale (n := n/2) (by omega)
  have w : n ≤ 19*m^3 := by
    have : 1 ≤ m^3 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨q,p,a,b⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have r : 2*q^3 ≤ n := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left b 3)).trans
    ((show 2*(2*m)^3 = 16*m^3 by ring).le.trans (by omega))
  have e := force_four d p r
  have f := Nat.pow_le_pow_left a.le 4
  have g : m^4 ≤ forcingNumber n k l-1 := by omega
  linarith only [Nat.pow_le_pow_left w 4,Nat.pow_le_pow_left g 3]

theorem erdos_766_four (ht : 2 ≤ t) (size : 2+2*t+j = k) (fit : l ≤ 3*t+j)
    (dense : Dense k l) : Both k l (4/3) := by
  have h := sandwich (a := fun n => forcingNumber n k l) (b := fun n => fixed n k l)
    (C := 130321) (D := max ((loss t j)^3) ((t-1)*t)) (u := 4) (v := 3) (by decide)
    (by
      filter_upwards [eventually_ge_atTop (16*100^3),eventually_ge_atTop (125*t^2)] with n hn hn'
      have b : 125*t^2 ≤ 8*(t-1)*n :=
        hn'.trans (Nat.le_mul_of_pos_left n (by omega))
      have p : 0 < t := by omega
      exact ⟨wenger_bound dense hn,(erdos_766_theta p b size fit).1,
        theta_power p b size fit (by omega)⟩)
  unfold Both
  norm_num at h ⊢
  exact h

def first (k : ℕ) := min ((k^2+48*k)/52) ((k^2+24*k)/32) + 1

theorem erdos_766_four_interval (hk : 8 ≤ k) (lo : first k ≤ l) (hi : 2*l+6 ≤ 3*k) :
    Both k l (4/3) := by
  apply erdos_766_four (t := (k-2)/2) (j := (k-2)%2) <;> try omega
  unfold first at lo
  unfold Dense
  omega

theorem orders_eight_to_twenty_two (hk : 8 ≤ k) (h : k ≤ 22) :
    k < first k ∧ first k ≤ k^2/4 ∧ Both k (first k) (4/3) := by
  have e : k < first k ∧ first k ≤ k^2/4 ∧ 2*first k+6 ≤ 3*k := by
    interval_cases k <;> decide
  exact ⟨e.1,e.2.1,erdos_766_four_interval hk le_rfl e.2.2⟩

#print axioms wenger_bound
#print axioms erdos_766_four
#print axioms erdos_766_four_interval
#print axioms orders_eight_to_twenty_two
end Bounds766.Wenger
