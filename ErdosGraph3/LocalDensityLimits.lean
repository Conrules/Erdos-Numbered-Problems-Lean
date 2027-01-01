import ErdosGraph3.LocalDensityLog

/-!
# Working with the lower limit

The log ratio is in [0,1] starting at n = 2. The lemmas here
include all required boundedness checks for real lower limits.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

open Bounds627.Scale (logs loglog)
open scoped Topology
variable {n p q r m k : ℕ} {u v A₀ ε : ℝ} {f : ℕ → ℝ}

def ratio (p q n : ℕ) := log (H p q n) / log n

lemma between (p q : ℕ) (l : 1 < n) : ratio p q n ∈ Set.Icc 0 1 := by
  have hn := log_pos (show (1:ℝ) < n by exact_mod_cast l)
  have h : (1:ℝ) ≤ H p q n := by exact_mod_cast H_pos l.le
  exact ⟨div_nonneg (log_nonneg h) hn.le,(div_le_one hn).mpr
    (log_le_log (zero_lt_one.trans_le h) (by exact_mod_cast H_le p q n))⟩

lemma zero_bound (p q : ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (ratio p q) :=
  isBoundedUnder_of_eventually_ge (a := 0)
    ((eventually_gt_atTop 1).mono fun _ h => (between p q h).1)

lemma one_bound (p q : ℕ) :
    IsCoboundedUnder (· ≥ ·) atTop (ratio p q) :=
  (isBoundedUnder_of_eventually_le (a := 1)
    (u := ratio p q) ((eventually_gt_atTop 1).mono fun _ h => (between p q h).2)).isCoboundedUnder_ge

theorem upper_limit (a : Tendsto f atTop (𝓝 u))
    (h : ∀ᶠ n in atTop, ratio p q n ≤ f n) : c p q ≤ u :=
  (liminf_le_liminf h (zero_bound p q) a.isCoboundedUnder_ge).trans a.liminf_eq.le

theorem lower_limit (a : Tendsto f atTop (𝓝 u))
    (h : ∀ᶠ n in atTop, f n ≤ ratio p q n) : u ≤ c p q :=
  a.liminf_eq.ge.trans (liminf_le_liminf h a.isBoundedUnder_ge (one_bound p q))

theorem c_le_one (p q : ℕ) : c p q ≤ 1 :=
  upper_limit tendsto_const_nhds ((eventually_gt_atTop 1).mono fun _ l => (between p q l).2)

theorem above (a : u < c p q) : ∀ᶠ n in atTop, u < ratio p q n :=
  eventually_lt_of_lt_liminf a (zero_bound p q)
#print axioms between
#print axioms upper_limit
#print axioms lower_limit
#print axioms c_le_one
#print axioms above
end Bounds667
