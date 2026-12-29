import ErdosGraph3.SevenCosetThinning
import ErdosGraph3.SevenLeafStep

/-!
# All four comparisons on seven vertices on infinitely many intervals

Take q=3^s and 2.1 q² ≤ n ≤ 3.4 q². The two field constructions
and the order comparison imply a gap of at least n√n/200
from nine to ten edges throughout each sufficiently large interval.
Combining the other three steps gives strict monotonicity there.
The intervals leave gaps, so eventual strictness at k=7 stays open.
-/

noncomputable section
namespace Bounds766.CosetGraph
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

open Bounds766.Brown
open scoped ENat
variable {n m k q s : ℕ}

open Filter

/-- This interval includes host orders on both sides of 3q². -/
def Band (q n : ℕ) : Prop := 21*q^2 ≤ 10*n ∧ 5*n ≤ 17*q^2

lemma band_large (h : cutoff ≤ n) (b : Band q n) : 1000 ≤ q := by
  by_contra! bad
  have v := Nat.pow_le_pow_left bad.le 2
  have t := b.2
  unfold cutoff at h
  omega

theorem erdos_766_nine_ten (h : cutoff ≤ n) (power : 3^s = q) (b : Band q n) :
    ((minExtremalNumber n 7 9).toNat:ℝ)+(n:ℝ)*Real.sqrt n/200 ≤
      (minExtremalNumber n 7 10).toNat := by
  have p := band_large h b
  have l : 143/200*(n:ℝ)*Real.sqrt n ≤ (minExtremalNumber n 7 10).toNat := by
    rcases le_total n (3*q^2) with t|t
    · exact from_below h t b.1 power p
    exact from_above h t b.2 power p
  linarith only [l,nine_threshold h]

theorem nine_lt_ten (h : cutoff ≤ n) (power : 3^s = q) (b : Band q n) :
    minExtremalNumber n 7 9 < minExtremalNumber n 7 10 := by
  obtain ⟨G,_,g⟩ := minimum n (k := 7) (l := 9) (by decide)
  obtain ⟨H,_,t⟩ := minimum n (k := 7) (l := 10) (by decide)
  have p : 0 < n := lt_of_lt_of_le (by decide : 0 < cutoff) h
  have w := erdos_766_nine_ten h power b
  rw [← g,← t,ENat.toNat_natCast,ENat.toNat_natCast] at w
  have u : (extremalNumber n G:ℝ) < extremalNumber n H :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) w
  rw [←g,←t]
  exact_mod_cast u

lemma all_of_step (h : 4*FieldGraph.largeOrder ≤ n)
    (step : minExtremalNumber n 7 9 < minExtremalNumber n 7 10) :
    StrictMonoOn (minExtremalNumber n 7) (Set.Ioc 7 (7^2/4)) := by
  intro a ha b hb ab
  have := ha.1
  have t : b ≤ 12 := hb.2
  rcases (show b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 by omega) with rfl|rfl|rfl|rfl
  · exact lt_of_le_of_lt (fixed_monotone n 7 (by omega : a ≤ 8)) (Leaf.eight_lt_nine h)
  · exact lt_of_le_of_lt (fixed_monotone n 7 (by omega : a ≤ 9)) step
  · exact lt_of_le_of_lt (fixed_monotone n 7 (by omega : a ≤ 10))
      (erdos_766_ten_eleven ((by decide : 8*4096^3 ≤ 4*FieldGraph.largeOrder).trans h))
  exact erdos_766_fixed_last (k := 7) (by decide)
    ((by decide : 7 ≤ 4*FieldGraph.largeOrder).trans h)
    ((by decide : sufficientOrder 7 ≤ 4*FieldGraph.largeOrder).trans h) (by omega) ab

theorem erdos_766_fixed_seven_band (h : 4*FieldGraph.largeOrder ≤ n)
    (power : 3^s = q) (b : Band q n) :
    StrictMonoOn (minExtremalNumber n 7) (Set.Ioc 7 (7^2/4)) :=
  all_of_step h (nine_lt_ten ((by decide : cutoff ≤ 4*FieldGraph.largeOrder).trans h)
    power b)

theorem erdos_766_fixed_seven_often :
    ∃ᶠ n : ℕ in atTop, StrictMonoOn (minExtremalNumber n 7) (Set.Ioc 7 (7^2/4)) := by
  apply frequently_atTop.mpr
  intro a
  let s := max a (4*FieldGraph.largeOrder)
  let q := 3^s
  have t : s < q := (show s < 2^s from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide) s)
  have d : s ≤ 3*q^2 := by nlinarith
  exact ⟨3*q^2,(le_max_left ..).trans d,erdos_766_fixed_seven_band
    ((le_max_right ..).trans d) (s := s) (q := q) rfl (by unfold Band; omega)⟩

#print axioms erdos_766_nine_ten
#print axioms nine_lt_ten
#print axioms erdos_766_fixed_seven_band
#print axioms erdos_766_fixed_seven_often
end Bounds766.CosetGraph
