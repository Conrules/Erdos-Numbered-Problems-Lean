import ErdosGraph3.SkewProfileErrors

/-!
# A finite inversion condition and an exponential rate

A strictly positive margin absorbs rounding. An arbitrarily
small increase in the exponential rate absorbs polynomial factors.
-/

noncomputable section
namespace Bounds563.Profile
open Finset SimpleGraph Filter Real Bounds563 Bounds563.Select Bounds563.Plan Bounds563.Entropy
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

variable {L R : List ℝ}

theorem finite (a : proper L) (i : 0 < t) (j : 0 < n)
    (h : α * L.length - L.length + bias L ≤ t * slack α L)
    (s : 2*cost L*t + (2*L.length + 2)*log (t+1:ℝ) + (log 4 + 2*extra L) ≤ log n) :
    L.length*t < F n α := by
  rw [←order_eq]
  refine Plan.force i (fits _ a) (acceptable a h) ?_
  have b := zero_lt_one.trans_le (need_one (fits t a))
  exact (log_le_log_iff (by positivity) (by positivity)).mp ((log_size i a).trans s)

lemma linear (h : 0 < p) (c : ℝ) : ∀ᶠ t : ℕ in atTop, c ≤ (t:ℝ)*p := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (c/p)] with t f
  exact (div_le_iff₀ h).mp f

lemma slow (h : 0 < p) (g : 0 < u) (v : ℝ) :
    ∀ᶠ t : ℕ in atTop, u * log (t+1:ℝ) + v ≤ t*p := by
  let x := 2*u/p
  have a : 0 < x := by unfold x;positivity
  have l : u / x = p/2 := by unfold x;field_simp
  filter_upwards [linear (half_pos h) (u * log x + p/2 + v)] with t i
  have r := log_le_sub_one_of_pos (show 0 < ((t:ℝ)+1)/x by positivity)
  rw [log_div (by positivity) a.ne'] at r
  have j : u * (((t:ℝ)+1)/x) = p/2 * (t+1) := by rw [←l];ring
  linarith only [i,j,g,mul_le_mul_of_nonneg_left r g.le]

theorem exponential (a : proper L) (h : 0 < slack α L) (v : 2*cost L < d) :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, 0 < n → (t:ℝ)*d ≤ log n → L.length*t < F n α := by
  filter_upwards [linear h (α * L.length - L.length + bias L),eventually_gt_atTop (0:ℕ),
    slow (sub_pos.mpr v) (by positivity : 0 < 2*(L.length:ℝ)+2) (log 4+2*extra L)]
    with t b i g
  intro n j z
  exact finite a i j b (by linarith only [z,g])
#print axioms finite
#print axioms linear
#print axioms slow
#print axioms exponential
end Bounds563.Profile
