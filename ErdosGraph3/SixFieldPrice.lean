import ErdosGraph3.SixFieldPattern
import Mathlib.Algebra.Field.ZMod

/-!
# A lower bound for the minimum over fixed patterns

For k ≥ 5 and l > ⌊(k−1)²/4⌋+1, every bipartite candidate
contains K₂,₃ and all other candidates are excluded by the
balanced cut. We use the lower-bound idea of Füredi,
New Asymptotics for Bipartite Turán Numbers (1996),
https://doi.org/10.1006/jcta.1996.0067 .
Each prime q ≥ 5 and each r with 2r < q and qr ≤ n gives a
bound. The order does not need to be a field order.
-/

noncomputable section
namespace Bounds766.FieldGraph
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open scoped ENat
variable {n k l q r m : ℕ}

/-- The size estimate rounded down. -/
def value (q r : ℕ) := q*r*(2*r-1)/2

lemma value_cap (hq : 4 ≤ q) (v : q*r ≤ n) : value q r ≤ n^2/4 := by
  have d : 4*r ≤ q*r := Nat.mul_le_mul_right r hq
  have h : 2*(q*r*(2*r-1)) ≤ n^2 := by
    have w : 2*(2*r-1) ≤ n := by omega
    exact (show 2*(q*r*(2*r-1)) = q*r*(2*(2*r-1)) by ring).le.trans
      ((Nat.mul_le_mul v w).trans_eq (sq n).symm)
  unfold value
  omega

theorem lower_prime (hk : 5 ≤ k) (hl : (k-1)^2/4 + 1 < l)
    (p : q.Prime) (hq : 4 ≤ q) (c : 2*r < q) (v : q*r ≤ n) :
    (value q r : ℕ∞) ≤ minExtremalNumber n k l := by
  let _ : Fact q.Prime := ⟨p⟩
  have two : (2:ZMod q) ≠ 0 := by
    rw [Ne,← Nat.cast_two,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  obtain ⟨J,h,e⟩ := field_order two (r := r) (n := n)
    (by rwa [ZMod.card]) (by rwa [ZMod.card])
  rw [ZMod.card] at e
  exact lower_pattern hk hl (value_cap hq v) ⟨J,h,by unfold value; omega⟩

theorem erdos_766_6_8 (p : q.Prime) (hq : 4 ≤ q) (c : 2*r < q) (v : q*r ≤ n) :
    (value q r : ℕ∞) ≤ minExtremalNumber n 6 8 :=
  lower_prime (by decide) (by decide) p hq c v

#print axioms value_cap
#print axioms lower_prime
#print axioms erdos_766_6_8
end Bounds766.FieldGraph
