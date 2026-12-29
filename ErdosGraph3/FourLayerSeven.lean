import ErdosGraph3.FourLayerGap
import ErdosGraph3.PrimeWindowIntervals

/-!
# Erdős 766. Eventual strict monotonicity through seven vertices

This is the minimum of extremal numbers for a fixed
forbidden graph. The short-interval prime theorem supplies
the four-layer graph close above every large host order,
removing the gaps between the earlier ternary bands.
-/

noncomputable section
namespace Bounds766.Layers
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

open Filter

variable {n k p : ℕ}

lemma above_half (h : 1/2*Real.sqrt n < (p:ℝ)) : n ≤ 4*p^2 := by
  have t : (n:ℝ) ≤ 4*(p:ℝ)^2 := by
    have u : Real.sqrt n ≤ 2*(p:ℝ) := by linarith
    linarith only [pow_le_pow_left₀ (Real.sqrt_nonneg _) u 2,
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast t

theorem erdos_766_gap_seven :
    ∀ᶠ n : ℕ in atTop, ((minExtremalNumber n 7 9).toNat:ℝ) + (n:ℝ)*Real.sqrt n/100 ≤
      (minExtremalNumber n 7 10).toNat := by
  filter_upwards [eventually_ge_atTop CosetGraph.cutoff,
    PrimeWindow.three_mod_four (A := 1/2) (C := 13/25) (by norm_num) (by norm_num)] with n h s
  obtain ⟨p,t,m,u,v⟩ := s
  exact four_gap h t m (above_half u) v.le

theorem erdos_766_fixed_seven :
    ∀ᶠ n : ℕ in atTop,
      StrictMonoOn (minExtremalNumber n 7) (Set.Ioc 7 (7^2/4)) := by
  filter_upwards [eventually_ge_atTop (4*FieldGraph.largeOrder),
    PrimeWindow.three_mod_four (A := 1/2) (C := 13/25) (by norm_num) (by norm_num)] with n h s
  obtain ⟨p,t,m,u,v⟩ := s
  exact four_strict h t m (above_half u) v.le

/-- The fixed forbidden graph formulation of the strictness question up to seven vertices. -/
theorem erdos_766_fixed_through_seven (hk : k ≤ 7) :
    ∀ᶠ n : ℕ in atTop,
      StrictMonoOn (minExtremalNumber n k) (Set.Ioc k (k^2/4)) := by
  rcases eq_or_lt_of_le hk with rfl|h
  · exact erdos_766_fixed_seven
  exact FieldGraph.erdos_766_fixed_through_six (by omega)

#print axioms erdos_766_gap_seven
#print axioms erdos_766_fixed_seven
#print axioms erdos_766_fixed_through_seven
end Bounds766.Layers
