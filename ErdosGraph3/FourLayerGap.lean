import ErdosGraph3.FourLayerLower

/-!
# A prime interval sufficient for all seven-vertex comparisons

The four-layer construction gives a gap of n√n/100
from nine to ten whenever there is a prime congruent
to three modulo four in [√n/2, 13√n/25].
-/

noncomputable section
namespace Bounds766.Layers
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

open scoped ENat

variable {p n : ℕ}

lemma estimate {m p n : ℝ} (a : 1250 ≤ n) (b : 0 < p)
    (c : p ≤ 13/25 * Real.sqrt n) (s : 3*n*(n-2) ≤ 8*p*m) :
    72/100*n*Real.sqrt n ≤ m := by
  have hn : 0 ≤ n := by linarith
  have t := mul_le_mul_of_nonneg_right c (show 0 ≤ n*Real.sqrt n by positivity)
  have w := congrArg (fun x : ℝ => n*x) (Real.sq_sqrt hn)
  apply le_of_mul_le_mul_left _ (show 0 < 8*p by positivity)
  linarith only [s,mul_le_mul_of_nonneg_right a hn,t,w]

theorem four_gap (large : CosetGraph.cutoff ≤ n)
    (prime : p.Prime) (mod : p % 4 = 3)
    (fit : n ≤ 4*p^2) (near : (p:ℝ) ≤ 13/25 * Real.sqrt n) :
    ((minExtremalNumber n 7 9).toNat:ℝ)+(n:ℝ)*Real.sqrt n/100 ≤
      (minExtremalNumber n 7 10).toNat := by
  have v : 1250 ≤ n := (by decide : 1250 ≤ CosetGraph.cutoff).trans large
  have q : 17 ≤ p := by
    by_contra! bad
    have := Nat.pow_le_pow_left (show p ≤ 16 by omega) 2
    omega
  have s := erdos_766_four_thin prime q mod (by omega) fit
  have d := estimate (by exact_mod_cast v) (by exact_mod_cast prime.pos) near s
  linarith only [d,CosetGraph.nine_threshold large]

theorem four_strict (large : 4*FieldGraph.largeOrder ≤ n)
    (prime : p.Prime) (mod : p % 4 = 3)
    (fit : n ≤ 4*p^2) (near : (p:ℝ) ≤ 13/25 * Real.sqrt n) :
    StrictMonoOn (minExtremalNumber n 7) (Set.Ioc 7 (7^2/4)) := by
  apply CosetGraph.all_of_step large
  have h := (by decide : CosetGraph.cutoff ≤ 4*FieldGraph.largeOrder).trans large
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < CosetGraph.cutoff) h
  have w := four_gap h prime mod fit near
  obtain ⟨G,_,g⟩ := minimum n (k := 7) (l := 9) (by decide)
  obtain ⟨H,_,t⟩ := minimum n (k := 7) (l := 10) (by decide)
  rw [← g,← t,ENat.toNat_natCast,ENat.toNat_natCast] at w
  have u : (extremalNumber n G:ℝ) < extremalNumber n H :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) w
  rw [← g,← t]
  exact_mod_cast u

#print axioms four_gap
#print axioms four_strict
end Bounds766.Layers
