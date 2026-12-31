import ErdosGraph3.PlaneLogParameters

/-!
# Verifying the estimates with logarithmic mean

Every fixed positive excess a permits the four estimates
for all sufficiently large n. This threshold is independent
of the family and the size of its ground set.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {n d q : ℕ} {a b c p t u v r x y z : ℝ}

def sampling (n : ℕ) (a : ℝ) := (1+a)*log n/n

lemma eventual (b : 0 < a) (h : (1+a)*exp (-t) ≤ a/2) (j : 4 ≤ (d:ℝ)*a) :
    ∀ᶠ n : ℕ in atTop,
      Conditions n d (sampling n a) t (a*log n) ∧ sampling n a ≤ 1 := by
  filter_upwards [eventually_ge_atTop (1:ℕ),scale (log 3) b,
    scale (t*d+log 3) (half_pos b),above (1+a) (half_pos b),
    scale (log 3+d+(d:ℝ)^2) zero_lt_one,above (1+a) zero_lt_one] with n e i l v g k
  have z : 0 < (n:ℝ) := by exact_mod_cast e
  have m : 0 ≤ log n := log_nonneg (by exact_mod_cast e)
  rw [one_mul,exp_log z] at k
  refine ⟨⟨e,?_,?_,i,?_,?_,?_⟩,(div_le_one z).mpr k⟩
  · unfold sampling
    positivity
  · rw [sampling,mul_div_cancel₀ _ z.ne']
    ring
  · linarith only [mul_le_mul_of_nonneg_right h m,l]
  · rw [show a*log n/2 = a/2*log n by ring]
    exact le_trans (by linarith : log n+a*log n ≤ (1+a)*log n) v
  linarith only [g,mul_le_mul_of_nonneg_right j m]
#print axioms eventual
end Bounds1159
