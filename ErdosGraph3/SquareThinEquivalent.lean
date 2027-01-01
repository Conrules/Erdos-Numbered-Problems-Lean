import ErdosGraph3.SquareThinInverse

/-!
# The four-vertex case of Erdős 667 is equivalent to Erdős 159

This comparison is unconditional. It identifies the remaining
assertion for four vertices with the polynomial improvement for
four-cycle versus clique Ramsey numbers. Neither open assertion
is assumed or concluded on its own.
-/

noncomputable section
namespace Bounds667.Square
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds552 (Thin thin_of_no_cycle)
open Bounds544.Shearer (deg)
open scoped Classical

open Filter
open Bounds627.Scale (logs loglog)
open scoped Topology
variable {k n m p q : ℕ} {a u v ε C : ℝ}

theorem upper_of_gap (a : 0 < u) (b : 1/u < c 4 3) : Upper u := by
  obtain ⟨N,h⟩ := eventually_atTop.1 (eventually_below a b)
  refine ⟨(N:ℝ)+2,fun k i => ?_⟩
  have t : 1 ≤ (k:ℝ)^u := one_le_rpow (by exact_mod_cast i) a.le
  have j : (N:ℝ)+2 ≤ ((N:ℝ)+2) * (k:ℝ)^u := le_mul_of_one_le_right (by positivity) t
  rcases le_or_gt (R4 k) N with l|l
  · have z : (R4 k:ℝ) ≤ N := by exact_mod_cast l
    exact (by linarith only [z] : (R4 k:ℝ) ≤ (N:ℝ)+2).trans j
  have w : 1 ≤ R4 k := by omega
  have v := h (R4 k - 1) (by omega) k i (by omega)
  rw [Nat.cast_sub w,Nat.cast_one] at v
  linarith only [v,t,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (zero_le_one.trans t)]

theorem middle_iff : 1/2 < c 4 3 ↔ PowerSaving := by
  rw [normalize]
  constructor
  · intro h
    obtain ⟨v,a,b⟩ := exists_between h
    have d : 0 < v := lt_trans (by norm_num) a
    refine ⟨1/v,by positivity,(div_lt_iff₀ d).mpr (by linarith),
      upper_of_gap (by positivity) ?_⟩
    simpa using b
  rintro ⟨u,a,b,h⟩
  exact lt_of_lt_of_le ((div_lt_div_iff₀ (by norm_num : (0:ℝ) < 2) a).mpr
    (by linarith only [b])) (h.lower a)

theorem four_equivalent : Strict 4 ↔ PowerSaving :=
  four_iff.trans middle_iff

theorem necessary (h : ∀ p, Strict p) : PowerSaving :=
  four_equivalent.mp (h 4)
#print axioms upper_of_gap
#print axioms middle_iff
#print axioms four_equivalent
#print axioms necessary
end Bounds667.Square
