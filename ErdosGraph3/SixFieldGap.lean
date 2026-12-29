import ErdosGraph3.SixFieldWindow
import ErdosGraph3.SquaresSix
import ErdosGraph3.ForcingEndpoint

/-!
# Comparing the two sides of the (6,7) to (6,8) step

Both comparisons are finite. The 0.60 lower coefficient
applies to a range of edge counts. The 0.59 upper coefficient
is a relaxed convenience bound for the fixed seven-edge
pattern from SquaresSix.
-/

noncomputable section
namespace Bounds766.FieldGraph
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open scoped ENat
variable {n k l q r m : ℕ}

lemma numeric_lower (cover : n ≤ 160500*m^2) :
    3/5*(n:ℝ)*Real.sqrt n ≤ 38640000*(m:ℝ)^3 := by
  have t : (n:ℝ) ≤ 160500*(m:ℝ)^2 := by exact_mod_cast cover
  have b : Real.sqrt n ≤ 401*(m:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [sq_nonneg (m:ℝ)]⟩
  have d := mul_le_mul t b (Real.sqrt_nonneg _) (by positivity)
  linarith only [d,show 0 ≤ (m:ℝ)^3 by positivity]

lemma numeric_upper (base : 160000 * 1000^2 ≤ n) :
    (extremalNumber n book:ℝ) ≤ 59/100*n*Real.sqrt n := by
  have t : (400000:ℝ)^2 ≤ n := by exact_mod_cast (show 400000^2 ≤ n by omega)
  have u : (400000:ℝ) ≤ Real.sqrt n := by
    nlinarith [Real.sqrt_nonneg n,Real.sq_sqrt (Nat.cast_nonneg n)]
  have r : (1411:ℝ)/1000 ≤ Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
  apply (extremal_book n).trans
  have v : (2-Real.sqrt 2)*Real.sqrt n + 14 ≤ 59/100*Real.sqrt n := by
    nlinarith [Real.sqrt_nonneg n]
  linarith only [mul_le_mul_of_nonneg_right v (Nat.cast_nonneg n)]

theorem fixed_scale (large : 1000 ≤ m) (base : 160000*m^2 ≤ n)
    (cover : n ≤ 160500*m^2) (p : Nat.Prime q) (lo : 540*m < q) (hi : q ≤ 660*m)
    (hk : 5 ≤ k) (hl : (k-1)^2/4 + 1 < l) (fit : l ≤ k.choose 2) :
    3/5*(n:ℝ)*Real.sqrt n ≤ (minExtremalNumber n k l).toNat := by
  obtain ⟨H,_,e⟩ := minimum n fit
  have z : 38640000*m^3 ≤ extremalNumber n H := by
    exact_mod_cast (in_window large base p lo hi hk hl).trans e.ge
  rw [← e,ENat.toNat_natCast]
  exact (numeric_lower cover).trans (by exact_mod_cast z)

theorem fixed_six_gap (large : 1000 ≤ m) (base : 160000*m^2 ≤ n)
    (cover : n ≤ 160500*m^2) (p : Nat.Prime q) (lo : 540*m < q) (hi : q ≤ 660*m) :
    ((minExtremalNumber n 6 7).toNat:ℝ) + (n:ℝ)*Real.sqrt n/100 ≤
      (minExtremalNumber n 6 8).toNat := by
  have t := fixed_scale large base cover p lo hi (k := 6) (l := 8)
    (by decide) (by decide) (by decide)
  have u := numeric_upper ((Nat.mul_le_mul_left 160000 (Nat.pow_le_pow_left large 2)).trans base)
  obtain ⟨H,_,e⟩ := minimum n (k := 6) (l := 7) (by decide)
  have z : extremalNumber n H ≤ extremalNumber n book := by
    exact_mod_cast e.le.trans (by_pattern _ book_size)
  rw [← e,ENat.toNat_natCast]
  linarith only [t,u,show (extremalNumber n H:ℝ) ≤ extremalNumber n book by exact_mod_cast z]

#print axioms numeric_upper
#print axioms fixed_scale
#print axioms fixed_six_gap
end Bounds766.FieldGraph
