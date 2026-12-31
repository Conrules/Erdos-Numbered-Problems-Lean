import ErdosGraph3.PartiteSecondUniform

/-!
# Erdős 1158: uniform second-order estimates

The error after the second term is relatively O_r(n^(−2/r))
for r ≥ 3 and O(n^(−3/4)) for r = 2. The order threshold in
the asymptotic statement depends on r and the tolerance alone.
-/

noncomputable section
namespace Bounds1158.Second
open Finset Filter Bounds1158.Matrix Bounds714.Second
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k l : ℕ} {x y z a b c d u v w D M A B L : ℝ}

theorem all_sizes (h : 0 < n) (p : 2 ≤ r) (j : 2 ≤ t) :
    (t.factorial:ℝ)*boxNumber n t r ≤
      (1 + (second t r + (coefficient r+r)/scale n r 2)/scale n r 1)*(n:ℝ)^(target t r) :=
  uniform_remainder h p j (scale_pos h _ _)
    (scale_anti h (by omega) (by decide : 1 ≤ 2)) (shift_all h p)

theorem larger_r (h : 0 < n) (p : 3 ≤ r) (j : 2 ≤ t) :
    (t.factorial:ℝ)*boxNumber n t r ≤
      (1 + (second t r + (coefficient r+r)/scale n r 1)/scale n r 1)*(n:ℝ)^(target t r) :=
  uniform_remainder h (by omega) j (scale_pos h _ _) le_rfl (shift_large h p)

theorem uniform_second (p : 2 ≤ r) (e : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 2 ≤ t →
      (t.factorial:ℝ)*boxNumber n t r ≤
        (1 + (second t r + c)/(n:ℝ)^((r:ℝ)⁻¹))*(n:ℝ)^(target t r) := by
  have g : Tendsto (fun n : ℕ => scale n r 2) atTop atTop := by
    have y : 0 < r := by omega
    exact (tendsto_rpow_atTop (by positivity : (0:ℝ) < ((r:ℝ)^2)⁻¹)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    (g.const_mul_atTop e).eventually (eventually_ge_atTop (coefficient r+r))] with n h i
  intro t j
  have b : (coefficient r+r)/scale n r 2 ≤ c := (div_le_iff₀ (scale_pos h _ _)).mpr i
  rw [← scale_one]
  refine (all_sizes h p j).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add le_rfl b) (scale_pos h _ _).le)

#print axioms all_sizes
#print axioms larger_r
#print axioms uniform_second
end Bounds1158.Second
