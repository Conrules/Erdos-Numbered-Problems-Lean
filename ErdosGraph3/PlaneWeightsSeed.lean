import ErdosGraph3.PlaneGreedyAffordable

/-!
# Weights at the end of the main stage

Use the smaller of two exponential weights centred on H.
The slope above the cap pays for early saturation. The
steeper side below it will keep the initial cost small.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {α β t x y z : ℝ} {n k m d s H : ℕ} {f : ℕ → ℝ}

def seed (H s : ℕ) := min ((2:ℝ)^s/2^H) ((4:ℝ)^s/4^H)

lemma seed_le_two (H s : ℕ) : seed H s ≤ (2:ℝ)^s/2^H := min_le_left _ _
lemma seed_le_four (H s : ℕ) : seed H s ≤ (4:ℝ)^s/4^H := min_le_right _ _

lemma seed_nn (H s : ℕ) : 0 ≤ seed H s := le_min (by positivity) (by positivity)

lemma seed_high (h : H ≤ s) : seed H s = (2:ℝ)^s/2^H := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [seed,pow_add,pow_add,mul_div_cancel_left₀ _ (by positivity),
    mul_div_cancel_left₀ _ (by positivity)]
  exact min_eq_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

lemma terminal (h : 2 ≤ H) : Terminal H (seed H) := by
  refine ⟨by omega,seed_nn _,?_,?_,?_,?_⟩
  · intro i j e
    unfold seed
    gcongr <;> norm_num
  · refine (seed_le_four _ _).trans ?_
    rw [pow_zero]
    exact one_div_le_one_div_of_le (by norm_num)
      ((show (16:ℝ) ≤ 4^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) h))
  · intro i e
    rw [seed_high e]
    exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) e)
  intro i
  unfold seed
  rw [pow_succ,pow_succ,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  refine min_le_min ?_ (le_of_eq (by ring))
  have : 0 ≤ (2:ℝ)^i/2^H := by positivity
  rw [show (2:ℝ)^i*2/2^H = 2*(2^i/2^H) by ring]
  linarith
#print axioms seed_high
#print axioms terminal
end Bounds1159.Greedy
