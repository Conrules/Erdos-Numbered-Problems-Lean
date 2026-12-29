import ErdosGraph3.ForcingGrowthLower

/-!
# A common finite comparison for both quantifier orders

Write A for the variable forcing threshold minus one, M for the
minimum of fixed-pattern Turán numbers. The lower bound on A
and the upper bound on M are the outer two estimates in a chain
that also contains the exact inequality A≤M.
-/

noncomputable section
namespace Bounds766.Growth
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown
open scoped Classical

variable {n k m p l a b t s : ℕ}
open scoped ENat

def fixed (n k l : ℕ) := (minExtremalNumber n k l).toNat

lemma upper_power (pos : 1 ≤ n) (u : Toll n s t a) :
    a^(s+1) ≤ max (s^(s+1)) t * n^(2*s+1) := by
  rcases le_total a (n*s) with e|e
  · apply (Nat.pow_le_pow_left e (s+1)).trans
    rw [mul_pow,mul_comm]
    exact Nat.mul_le_mul (le_max_left ..) (Nat.pow_le_pow_right pos (by omega))
  exact (Nat.pow_le_pow_left (show a ≤ 2*a-n*s by omega) _).trans
    ((power_price u).trans (Nat.mul_le_mul_right _ (le_max_right ..)))

theorem upper_fixed (h : 1 ≤ n) (size : s+1+(t+1) = k) (fit : l ≤ (s+1)*(t+1)) :
    (fixed n k l)^(s+1) ≤ max (s^(s+1)) t * n^(2*s+1) := by
  obtain ⟨e,v,w⟩ := pattern_price n size fit
  rw [fixed,← v,ENat.toNat_natCast]
  exact upper_power h w

lemma middle (size : s+1+(t+1) = k) (fit : l ≤ (s+1)*(t+1)) (n : ℕ) :
    forcingNumber n k l-1 ≤ fixed n k l := by
  obtain ⟨e,v,_⟩ := pattern_price n size fit
  rw [fixed,← v,ENat.toNat_natCast]
  exact_mod_cast (variable_le_fixed n k l).trans v.ge

theorem erdos_766_pair_finite (h : 8 ≤ n) (hk : 4 ≤ k)
    (dense : k^2+2*k < 8*l) (fit : l ≤ 2*(k-2)) :
    n^3 ≤ 32768*(forcingNumber n k l-1)^2 ∧
    forcingNumber n k l-1 ≤ fixed n k l ∧
    (fixed n k l)^2 ≤ (k-3)*n^3 := by
  have sz : 1+1+(k-3+1) = k := by omega
  have t : l ≤ (1+1)*(k-3+1) := by omega
  have g := upper_fixed (by omega : 1 ≤ n) sz t
  rw [one_pow,max_eq_right (by omega : 1 ≤ k-3)] at g
  exact ⟨from_pair hk dense h,middle sz t n,g⟩

theorem erdos_766_triple_finite (h : 16*100^3 ≤ n) (hk : 6 ≤ k)
    (dense : k^2+2*k < 6*l) (fit : l ≤ 3*(k-3)) :
    n^5 ≤ 2476099*(forcingNumber n k l-1)^3 ∧
    forcingNumber n k l-1 ≤ fixed n k l ∧
    (fixed n k l)^3 ≤ max 8 (k-4)*n^5 := by
  have sz : 2+1+(k-4+1) = k := by omega
  have t : l ≤ (2+1)*(k-4+1) := by omega
  exact ⟨from_triple hk dense h,middle sz t n,upper_fixed (by omega) sz t⟩

#print axioms upper_fixed
#print axioms erdos_766_pair_finite
#print axioms erdos_766_triple_finite
end Bounds766.Growth
