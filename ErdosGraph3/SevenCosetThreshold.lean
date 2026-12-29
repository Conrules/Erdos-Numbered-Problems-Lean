import ErdosGraph3.SevenCosetMass

/-!
# A comparison point for nine and ten edges

The fourth-root error is already below the required margin
when n reaches 8·4096³. The ternary construction has a separate
lower estimate at and above its natural order.
-/

noncomputable section
namespace Bounds766.CosetGraph
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

open Bounds766.Brown
open scoped ENat
variable {n m k q s : ℕ}

def cutoff := 8*4096^3

lemma nine_threshold (h : cutoff ≤ n) :
    ((minExtremalNumber n 7 9).toNat:ℝ) ≤ 71/100*n*Real.sqrt n := by
  have t : ((800:ℝ)^2)^2 ≤ n := by
    exact_mod_cast (show (800^2)^2 ≤ n from le_trans (by decide : (800^2)^2 ≤ cutoff) h)
  have a : 800^2 ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt t
  have b : 800 ≤ Real.sqrt (Real.sqrt n) := by simpa using Real.sqrt_le_sqrt a
  have c : Real.sqrt 2 ≤ 283/200 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have r : Real.sqrt 2/2*Real.sqrt n + (Real.sqrt (Real.sqrt n)+9/2)
      ≤ 71/100*Real.sqrt n := by
    nlinarith [Real.sqrt_nonneg n,Real.sq_sqrt (Real.sqrt_nonneg n)]
  exact (nine_upper n).trans (by
    linarith only [mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α := ℝ) n)])

lemma mass_numeric (h : 1000 ≤ q) : 449/100*(q:ℝ)^3 ≤ mass q := by
  have g : 449*q^3 ≤ 100*mass q := by
    have p := Nat.mul_le_mul_left (q^2) (show 3*q-1+1 = 3*q by omega).ge
    have t := Nat.mul_le_mul_left (q^2) h
    have u : 1 ≤ q^2 := by nlinarith
    have d : 3*q^2*(3*q-1) ≤ 2*mass q + 1 := by unfold mass; omega
    linarith only [p,t,u,d]
  have a : 449*(q:ℝ)^3 ≤ 100*mass q := by exact_mod_cast g
  linarith

lemma ten_at_or_above (h : cutoff ≤ n) (v : 3*q^2 ≤ n) (power : 3^s = q)
    (b : 1000 ≤ q) : 449/100*(q:ℝ)^3 ≤ (minExtremalNumber n 7 10).toNat := by
  obtain ⟨H,_,e⟩ := minimum n (k := 7) (l := 10) (by decide)
  have t : mass q ≤ extremalNumber n H := by
    exact_mod_cast (three_lower h v power).trans e.ge
  rw [← e,ENat.toNat_natCast]
  exact (mass_numeric b).trans (by exact_mod_cast t)

lemma from_above (h : cutoff ≤ n) (v : 3*q^2 ≤ n) (u : 5*n ≤ 17*q^2)
    (power : 3^s = q) (b : 1000 ≤ q) :
    143/200*(n:ℝ)*Real.sqrt n ≤ (minExtremalNumber n 7 10).toNat := by
  apply le_trans _ (ten_at_or_above h v power b)
  have g : 5*(n:ℝ) ≤ 17*(q:ℝ)^2 := by exact_mod_cast u
  have w : Real.sqrt n ≤ 369/200*q := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (q:ℝ)]⟩
  linarith only [mul_le_mul g w (Real.sqrt_nonneg _) (by positivity),
    show 0 ≤ (q:ℝ)^3 by positivity]

#print axioms nine_threshold
#print axioms mass_numeric
#print axioms ten_at_or_above
#print axioms from_above
end Bounds766.CosetGraph
