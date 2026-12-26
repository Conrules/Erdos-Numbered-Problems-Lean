import ErdosGraph3.RadoJoint
import ErdosGraph3.RadoDigraph

/-!
# Erdős problem 112, a three-quarter quadratic estimate

For all n >= 1, 4 k(n,3) + 7 <= 3 n^2 + 8 n.
There are no finite computation assumptions. The stronger induction
bound below includes the total deficit, at coefficient 2.5k+10
on the order of a graph with independence number at most k.

The estimate addresses finite orders. For sufficiently large n one
has the stronger asymptotic order n^2/log n by Ihringer, Rajendraprasad
and Weinert (arXiv:1707.09556).
-/

noncomputable section
namespace Bounds112
open Finset Quarter

theorem Limited.quarter {V : Type} {G : V → V → Prop} {s : Finset V} {k : ℕ}
    (h : Limited G k s) : Estimate G k s := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases z : #s = 0
    · unfold Estimate
      rw [deficit,z]
      simp only [Nat.cast_zero,mul_zero,zero_tsub,add_zero]
      unfold W P
      positivity
    cases k with
    | zero =>
      have := h.order
      omega
    | succ k =>
      exact h.coupled_induction (fun j hj t ht => ih j hj (s := t) ht) (Nat.pos_of_ne_zero z)

theorem Limited.quarter_order {V : Type} {G : V → V → Prop} {s : Finset V} {k : ℕ}
    (h : Limited G k s) : 4 * #s ≤ 3*k^2 + 14*k := by
  have b := h.quarter.order
  unfold P at b
  have q : 4*(#s : ℝ) ≤ 3*(k : ℝ)^2 + 14*k := by linarith only [b]
  exact_mod_cast q

theorem upper_quarter {n : ℕ} (hn : 1 ≤ n) :
    4 * dirRamsey3 n + 7 ≤ 3*n^2 + 8*n := by
  obtain _|k := n
  · omega
  have b : Ceiling k ((3*k^2+14*k)/4) := by
    intro V G s h
    have := h.quarter_order
    omega
  have z := b.ramsey
  have q : 3*(k+1)^2 + 8*(k+1) = 3*k^2 + 14*k + 11 := by ring
  omega

theorem erdos112_quarter {n : ℕ} (hn : 1 ≤ n) :
    4 * directed n 3 + 7 ≤ 3*n^2 + 8*n := by
  rw [directed_three]
  exact upper_quarter hn

theorem erdos112_at_100 : directed 100 3 ≤ 7698 := by
  have := erdos112_quarter (n := 100) (by decide)
  norm_num at this
  omega

theorem erdos112_at_256 : directed 256 3 ≤ 49662 := by
  have := erdos112_quarter (n := 256) (by decide)
  norm_num at this
  omega

#print axioms Limited.quarter_order
#print axioms erdos112_quarter
#print axioms erdos112_at_100
#print axioms erdos112_at_256
end Bounds112
