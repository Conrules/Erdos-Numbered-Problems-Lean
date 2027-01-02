import ErdosGraph3.LocalGirthClique

/-!
# Rounding the radius scale

Use the ceiling of the kth root of n/m, with m equal to
one or two according to the available packing inequality.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

def radius (m k n : ℕ) := ((n:ℝ) / m) ^ (1 / (k:ℝ))
def cutoff (m k n : ℕ) := ⌈radius m k n⌉₊

lemma radius_pos (u : 1 ≤ m) (i : 1 ≤ n) (k : ℕ) : 0 < radius m k n := by
  have h : 0 < (m:ℝ) := Nat.cast_pos.mpr u
  have t : 0 < (n:ℝ) := Nat.cast_pos.mpr i
  unfold radius
  positivity

lemma radius_log (u : 1 ≤ m) (i : 1 ≤ n) (k : ℕ) :
    log (radius m k n) = (log n - log m) / k := by
  have h : 0 < (m:ℝ) := Nat.cast_pos.mpr u
  have t : 0 < (n:ℝ) := Nat.cast_pos.mpr i
  rw [radius,log_rpow (by positivity),log_div t.ne' h.ne',div_mul_eq_mul_div,one_mul]

lemma radius_le (m k n : ℕ) : radius m k n ≤ cutoff m k n := Nat.le_ceil _

theorem scaled (u : 1 ≤ m) (b : 1 ≤ k) (n : ℕ) :
    n ≤ m * cutoff m k n ^ k := by
  have h : 0 < (m:ℝ) := Nat.cast_pos.mpr u
  have t := pow_le_pow_left₀ (show 0 ≤ radius m k n by unfold radius; positivity)
    (radius_le m k n) k
  rw [radius,one_div,Real.rpow_inv_natCast_pow (by positivity) (by omega),div_le_iff₀ h,
    mul_comm] at t
  exact_mod_cast t

lemma scale_large (u : 1 ≤ m) (b : 1 ≤ k) (w : m*p^k ≤ n) :
    p ≤ cutoff m k n := by
  have r := Nat.le_of_mul_le_mul_left (w.trans (scaled u b n)) u
  by_contra! l
  exact (Nat.pow_lt_pow_left l (by omega : k ≠ 0)).not_ge r
#print axioms radius_log
#print axioms scaled
#print axioms scale_large
end Bounds667.Growth
