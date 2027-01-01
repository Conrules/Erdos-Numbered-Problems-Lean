import ErdosGraph3.SplitScreenLaws

/-!
# A common part in both densities and atom masses

Keep at most the first density, the second density, and the
first conditional mass expressed in units of the second base.
This permits a factor one in the response estimate. Points
with zero base mass are allowed.
-/

noncomputable section
namespace Bounds562.Star.Screen
open Finset Real Split
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ ρ ξ ζ : Law X} {ν τ : Law Y} {F G : X → Y → ℝ}
  {a b c r R L H M δ η ε e : ℝ}

def common (u v a b : ℝ) := min b (min a (u*a/v))

lemma common_pos (i : 0 ≤ a) (j : 0 ≤ b) {u v : ℝ} (s : 0 ≤ u) (t : 0 ≤ v) :
    0 ≤ common u v a b :=
  le_min j (le_min i (div_nonneg (mul_nonneg s i) t))

lemma common_left (u v a b : ℝ) : common u v a b ≤ a :=
  (min_le_right _ _).trans (min_le_left _ _)

lemma common_right (u v a b : ℝ) : common u v a b ≤ b := min_le_left _ _

lemma common_paid {u v : ℝ} (s : 0 ≤ u) (t : 0 ≤ v) (i : 0 ≤ a) (b : ℝ) :
    v*common u v a b ≤ u*a := by
  rcases t.eq_or_lt with h|h
  · rw [←h,zero_mul]
    exact mul_nonneg s i
  rw [mul_comm,←le_div_iff₀ h]
  exact (min_le_right _ _).trans (min_le_right _ _)

lemma clipped {u v : ℝ} (t : 0 ≤ v) (i : 0 ≤ a) (b : ℝ) :
    v*(b - common u v a b) ≤ |u*a - v*b| + |u-v| * a := by
  have hi := mul_le_mul_of_nonneg_right (le_abs_self (u-v)) i
  have z := mul_nonneg (abs_nonneg (u-v)) i
  have l := neg_le_abs (u*a - v*b)
  rcases t.eq_or_lt with h|h
  · rw [←h] at z ⊢
    rw [zero_mul]
    exact add_nonneg (abs_nonneg _) z
  unfold common
  rcases min_choice b (min a (u*a/v)) with p|p
  · rw [p,sub_self,mul_zero]
    exact add_nonneg (abs_nonneg _) z
  rw [p]
  rcases min_choice a (u*a/v) with q|q
  · rw [q]
    linarith only [hi,l]
  rw [q,mul_sub,mul_div_cancel₀ _ h.ne']
  linarith only [l,z]

#print axioms common_paid
#print axioms clipped
end Bounds562.Star.Screen
