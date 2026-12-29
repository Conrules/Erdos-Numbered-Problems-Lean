import ErdosGraph3.SevenBrownLower
import ErdosGraph3.ForcingPrice

/-!
# The jump from ten to eleven edges on seven vertices

The ten-edge pattern K₂,₅ has a quadratic star bound. At
eleven edges every admissible bipartite pattern contains K₃,₃.
The change of exponent gives a finite threshold for strictness.
-/

noncomputable section
namespace Bounds766.Brown
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {n k m p l a b t s : ℕ}
open scoped ENat

lemma power_price (h : Toll n s t a) :
    (2*a-n*s)^(s+1) ≤ t*n^(2*s+1) := by
  refine h.trans ?_
  have b := Nat.descFactorial_le_pow n (s+1)
  refine (Nat.mul_le_mul_left (n^s) (Nat.mul_le_mul_right t b)).trans_eq ?_
  rw [show 2*s+1=s+(s+1) by omega,pow_add]
  ring

theorem ten_price (n : ℕ) : (2*(minExtremalNumber n 7 10).toNat - n)^2 ≤ 4*n^3 := by
  obtain ⟨e,u,v⟩ := pattern_price n (k := 7) (l := 10) (s := 1) (t := 4)
    (by decide) (by decide)
  rw [← u,ENat.toNat_natCast]
  simpa only [mul_one] using power_price v

lemma compare_powers (u : 4096 ≤ m) (v : n ≤ 9*m^3)
    (h : (2*a-n)^2 ≤ 4*n^3) (e : m^5 ≤ 2*b) : a < b := by
  by_contra! bad
  have r : 10*n ≤ m^5 := by
    have t : 90 ≤ m^2 := by nlinarith
    exact (Nat.mul_le_mul_left 10 v).trans
      (by linarith only [Nat.mul_le_mul_right (m^3) t])
  have t : 9*m^5 ≤ 10*(2*a-n) := by omega
  have f : (9*m^5)^2 ≤ 10^2*(4*(9*m^3)^3) := (Nat.pow_le_pow_left t 2).trans (by
    rw [mul_pow]
    exact Nat.mul_le_mul_left (10^2)
      (h.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left v 3))))
  have w : 0 < m^9 := Nat.pow_pos (by omega)
  linarith only [f,w,Nat.mul_le_mul_right (m^9) u]

theorem erdos_766_ten_eleven (h : 8*4096^3 ≤ n) :
    minExtremalNumber n 7 10 < minExtremalNumber n 7 11 := by
  obtain ⟨m,p,v,t,u⟩ := scale ((by decide : 8*100^3 ≤ 8*4096^3).trans h)
  have f : 4096 ≤ m := by
    by_contra! bad
    exact t.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show m+1 ≤ 4096 by omega) 3)).trans h)
  have e := lower_at_scale p v (k := 7) (l := 11) (by decide) (by decide)
  have b := compare_powers f u (ten_price n) e
  obtain ⟨G,_,g⟩ := minimum n (k := 7) (l := 10) (by decide)
  obtain ⟨H,_,j⟩ := minimum n (k := 7) (l := 11) (by decide)
  rw [← g,← j,ENat.toNat_natCast,ENat.toNat_natCast] at b
  rw [← g,← j]
  exact_mod_cast b

theorem fixed_cubic (h : 8*100^3 ≤ n) (dense : (k+1)^2 < 6*l)
    (fit : l ≤ k.choose 2) :
    n^5 ≤ 472392*((minExtremalNumber n k l).toNat)^3 := by
  obtain ⟨m,p,v,_,z⟩ := scale h
  have b := lower_at_scale p v dense fit
  linarith only [Nat.pow_le_pow_left b 3,Nat.pow_le_pow_left z 5]

#print axioms ten_price
#print axioms erdos_766_ten_eleven
#print axioms fixed_cubic
end Bounds766.Brown
