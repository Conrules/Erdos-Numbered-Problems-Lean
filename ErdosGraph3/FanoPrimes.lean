import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Small square classes in a fixed progression

Take primes congruent to -1 modulo 840.
The supplementary laws and quadratic reciprocity give
the five signs needed for the seven-layer construction.
-/

noncomputable section
namespace Bounds766.Fano
open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

lemma squares (r : p % 840 = 839) :
    ¬ IsSquare (-1:ZMod p) ∧ IsSquare (2:ZMod p) ∧ IsSquare (3:ZMod p) ∧
      IsSquare (5:ZMod p) ∧ IsSquare (7:ZMod p) := by
  have a : p % 4 = 3 := by omega
  have b : p ≠ 2 := by omega
  refine ⟨fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) a,
    (ZMod.exists_sq_eq_two_iff b).mpr (by omega),?_,?_,?_⟩
  · let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have e : (p:ZMod 3) = -1 := by
      rw [(ZMod.natCast_eq_natCast_iff' p 2 3).mpr (by omega)]
      decide
    have t := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (q := 3) a
      (by decide) (by omega)
    rw [e,ZMod.exists_sq_eq_neg_one_iff] at t
    simpa using t.mpr (by decide)
  · let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have e : (p:ZMod 5) = -1 := by
      rw [(ZMod.natCast_eq_natCast_iff' p 4 5).mpr (by omega)]
      decide
    have t := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (by decide) b
    rw [e,ZMod.exists_sq_eq_neg_one_iff] at t
    simpa using t.mp (by decide)
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have e : (p:ZMod 7) = -1 := by
    rw [(ZMod.natCast_eq_natCast_iff' p 6 7).mpr (by omega)]
    decide
  have t := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (q := 7) a
    (by decide) (by omega)
  rw [e,ZMod.exists_sq_eq_neg_one_iff] at t
  simpa using t.mpr (by decide)

#print axioms squares
end Bounds766.Fano
