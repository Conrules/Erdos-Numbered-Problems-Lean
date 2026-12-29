import ErdosGraph3.SevenCosetThreshold
import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity

/-!
# Transferring a lower bound down from a ternary order

For each fixed forbidden graph the extremal edge density per
unordered pair is nonincreasing in the host order. Choosing a
minimizer at the smaller order passes the property to the minimum.
-/

noncomputable section
namespace Bounds766.CosetGraph
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

open Bounds766.Brown
open scoped ENat
variable {n m k q s : ℕ}

theorem thin_lower (h : 2 ≤ n) (v : n ≤ m) (fit : s ≤ k.choose 2) :
    ((minExtremalNumber m k s).toNat:ℝ)*n*((n:ℝ)-1) ≤
    ((minExtremalNumber n k s).toNat:ℝ)*m*((m:ℝ)-1) := by
  obtain ⟨A,_,a⟩ := minimum m fit
  obtain ⟨B,r,b⟩ := minimum n fit
  have u : extremalNumber m A ≤ extremalNumber m B := by
    exact_mod_cast a.le.trans (by_pattern _ r)
  have d : (extremalNumber m B:ℝ)/(m.choose 2) ≤ (extremalNumber n B:ℝ)/(n.choose 2) :=
    antitoneOn_extremalNumber_div_choose_two B h (h.trans v) v
  have p : (0:ℝ) < m.choose 2 := by exact_mod_cast Nat.choose_pos (h.trans v)
  have t : (0:ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos h
  have l := (div_le_div_iff₀ p t).mp
    ((div_le_div_of_nonneg_right (show (extremalNumber m A:ℝ) ≤ extremalNumber m B
      by exact_mod_cast u) p.le).trans d)
  rw [Nat.cast_choose_two,Nat.cast_choose_two] at l
  rw [← a,← b,ENat.toNat_natCast,ENat.toNat_natCast]
  linarith only [l]

lemma thinner {e g r z : ℝ} (hr : 1000 ≤ r) (hz : 0 < z) (he : 0 ≤ e)
    (bound : 449/100*z^3 ≤ g)
    (thin : g*r*(r-1) ≤ e*(3*z^2)*(3*z^2-1)) :
    497/1000*r^2 ≤ z*e := by
  have a : 0 ≤ r := by linarith
  have c := mul_le_mul_of_nonneg_right bound (show 0 ≤ r*(r-1) by nlinarith)
  have w : (497/1000*r^2)*(9*z^3) ≤ z*e*(9*z^3) := by
    have q := mul_le_mul_of_nonneg_right hr (show 0 ≤ r*z^3 by positivity)
    linarith only [c,thin,q,show 0 ≤ e*z^2 by positivity,show 0 ≤ r*z^3 by positivity]
  exact le_of_mul_le_mul_right w (by positivity)

lemma from_below (h : cutoff ≤ n) (v : n ≤ 3*q^2) (u : 21*q^2 ≤ 10*n)
    (power : 3^s = q) (b : 1000 ≤ q) :
    143/200*(n:ℝ)*Real.sqrt n ≤ (minExtremalNumber n 7 10).toNat := by
  have p : 1000 ≤ n := (by decide : 1000 ≤ cutoff).trans h
  have g := ten_at_or_above (h.trans v) le_rfl power b
  have l := thin_lower (by omega : 2 ≤ n) v (k := 7) (s := 10) (by decide)
  push_cast at l
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have w := thinner (by exact_mod_cast p : (1000:ℝ) ≤ n) qp (by positivity) g l
  have r : 36/25*(q:ℝ) ≤ Real.sqrt n := by
    have t : 21*(q:ℝ)^2 ≤ 10*n := by exact_mod_cast u
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),Real.sqrt_nonneg n]
  apply le_of_mul_le_mul_left _ qp
  have a := mul_le_mul_of_nonneg_right r (show 0 ≤ (n:ℝ)*Real.sqrt n by positivity)
  linarith only [a,w,congrArg (fun x : ℝ => (n:ℝ)*x)
    (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)),sq_nonneg (n:ℝ)]

#print axioms thin_lower
#print axioms thinner
#print axioms from_below
end Bounds766.CosetGraph
