import ErdosGraph3.CrownEight
import ErdosGraph3.ShortJumpSteps
import ErdosGraph3.BipartiteCountSteps
import ErdosGraph3.ForcingEndpoint
import ErdosGraph3.FourLayerSeven

/-!
# Erdős 766. Fixed-pattern comparisons through order eight

The combined result covers every pair of edge counts
in the proposed range up to eight vertices, except for
the comparison of fourteen and fifteen on eight vertices.
This includes comparisons across that pair.
-/

noncomputable section
namespace Bounds766.Crown
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open Filter

theorem eight_except :
    ∀ᶠ n : ℕ in atTop, ∀ l m : ℕ, 8 < l → l < m → m ≤ 16 →
      (l ≠ 14 ∨ m ≠ 15) →
      minExtremalNumber n 8 l < minExtremalNumber n 8 m := by
  obtain ⟨a,b⟩ := Sampling.erdos_766_eight_both
  filter_upwards [Count.strict_steps,Fan.strict,erdos_766_eleven_twelve,a 1,b 1,
    erdos_766_fixed_terminal 8] with n g h i j k t
  intro l m r s v w
  by_cases e : m = 16
  · subst m
    exact t l r s
  have u : l ≤ 13 := by omega
  have q : minExtremalNumber n 8 l < minExtremalNumber n 8 (l+1) := by
    interval_cases l
    · exact g.1
    · exact h
    · exact i
    · simpa using j.2
    simpa using k.2
  exact q.trans_le (fixed_monotone n 8 s)

theorem erdos_766_through_eight {k : ℕ} (hk : k ≤ 8) :
    ∀ᶠ n : ℕ in atTop, ∀ l m : ℕ, k < l → l < m → m ≤ k^2/4 →
      (k ≠ 8 ∨ l ≠ 14 ∨ m ≠ 15) →
      minExtremalNumber n k l < minExtremalNumber n k m := by
  rcases eq_or_lt_of_le hk with rfl|u
  · filter_upwards [eight_except] with n t
    exact fun l m a b c e => t l m a b c (e.resolve_left (not_not.mpr rfl))
  filter_upwards [Layers.erdos_766_fixed_through_seven (show k ≤ 7 by omega)] with n t
  exact fun _ _ a b c _ => t ⟨a,b.le.trans c⟩ ⟨a.trans b,c⟩ b

#print axioms eight_except
#print axioms erdos_766_through_eight
end Bounds766.Crown
