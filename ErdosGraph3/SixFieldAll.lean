import ErdosGraph3.SixFieldGap
import ErdosGraph3.SixPrimeExists
import Mathlib.Tactic.IntervalCases

/-!
# Strict monotonicity for all fixed-pattern steps through k=6

In the first nontrivial interval (k=6), the seven-edge
minimum is separated from the eight-edge minimum by at
least n√n/100 for all n ≥ largeOrder. The upper endpoint
argument supplies the remaining step 8 to 9. All quantities
refer to minExtremalNumber, with a fixed forbidden graph.
-/

noncomputable section
namespace Bounds766.FieldGraph
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {n k l : ℕ}
open Filter
open scoped ENat

def largeOrder : ℕ := 160500*90000^2

lemma field_choice (h : largeOrder ≤ n) :
    ∃ m q : ℕ, 1000 ≤ m ∧ 160000*m^2 ≤ n ∧ n ≤ 160500*m^2 ∧
      q.Prime ∧ 540*m < q ∧ q ≤ 660*m := by
  obtain ⟨m,u,v,w⟩ := window_cover ((by decide : 160000*1000^2 ≤ largeOrder).trans h)
  have t : 90000 ≤ m := by unfold largeOrder at h; nlinarith
  obtain ⟨q,p,a,b⟩ := Interval.field_prime t
  exact ⟨m,q,u,v,w,p,a,b⟩

theorem fixed_lower (h : largeOrder ≤ n) (hk : 5 ≤ k)
    (hl : (k-1)^2/4 + 1 < l) (fit : l ≤ k.choose 2) :
    3/5*(n:ℝ)*Real.sqrt n ≤ (minExtremalNumber n k l).toNat := by
  obtain ⟨_,_,u,v,w,p,a,b⟩ := field_choice h
  exact fixed_scale u v w p a b hk hl fit

theorem erdos_766_seven_eight (h : largeOrder ≤ n) :
    ((minExtremalNumber n 6 7).toNat:ℝ) + (n:ℝ)*Real.sqrt n/100 ≤
      (minExtremalNumber n 6 8).toNat := by
  obtain ⟨_,_,u,v,w,p,a,b⟩ := field_choice h
  exact fixed_six_gap u v w p a b

theorem seven_lt_eight (h : largeOrder ≤ n) :
    minExtremalNumber n 6 7 < minExtremalNumber n 6 8 := by
  obtain ⟨G,_,g⟩ := minimum n (k := 6) (l := 7) (by decide)
  obtain ⟨H,_,t⟩ := minimum n (k := 6) (l := 8) (by decide)
  have p : 0 < n := lt_of_lt_of_le (by decide : 0 < largeOrder) h
  have b := erdos_766_seven_eight h
  rw [← g, ← t, ENat.toNat_natCast, ENat.toNat_natCast] at b
  have u : (extremalNumber n G:ℝ) < extremalNumber n H :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) b
  rw [←g,←t]
  exact_mod_cast u

theorem strict_six_of_gap (hn : 129 ≤ n)
    (step : minExtremalNumber n 6 7 < minExtremalNumber n 6 8) :
    StrictMonoOn (minExtremalNumber n 6) (Set.Ioc 6 (6^2/4)) := by
  intro a ha b hb ab
  obtain ⟨u,v⟩ := ha
  obtain ⟨w,t⟩ := hb
  change b ≤ 9 at t
  rcases eq_or_lt_of_le t with rfl|low
  · exact erdos_766_fixed_last (k := 6) (by decide) (by omega) (by exact hn) (by omega) ab
  obtain rfl : a = 7 := by omega
  obtain rfl : b = 8 := by omega
  exact step

theorem erdos_766_fixed_six (h : largeOrder ≤ n) :
    StrictMonoOn (minExtremalNumber n 6) (Set.Ioc 6 (6^2/4)) :=
  strict_six_of_gap (le_trans (by decide : 129 ≤ largeOrder) h) (seven_lt_eight h)

theorem erdos_766_fixed_through_six (hk : k ≤ 6) :
    ∀ᶠ n : ℕ in atTop, StrictMonoOn (minExtremalNumber n k) (Set.Ioc k (k^2/4)) := by
  filter_upwards [eventually_ge_atTop largeOrder] with n h
  rcases eq_or_lt_of_le hk with rfl|t
  · exact erdos_766_fixed_six h
  intro a ha b hb ab
  have v : k^2/4 ≤ k+1 := by interval_cases k <;> decide
  have := ha.1
  have := hb.2
  omega

#print axioms fixed_lower
#print axioms erdos_766_seven_eight
#print axioms erdos_766_fixed_six
#print axioms erdos_766_fixed_through_six
end Bounds766.FieldGraph
