import ErdosGraph3.PlaneLogConditions

/-!
# Choosing fixed parameters for the alteration

For a positive excess a choose d and t independently of n.
The sampling mean will be (1+a) log n.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {n d q : ℕ} {a b c p t u v r x y z : ℝ}

lemma scale (a : ℝ) (b : 0 < x) :
    ∀ᶠ n : ℕ in atTop, a ≤ x*log n :=
  ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop b).eventually
    (eventually_ge_atTop a)

lemma above (a : ℝ) (b : 0 < x) :
    ∀ᶠ n : ℕ in atTop, a*log n ≤ exp (x*log n) := by
  filter_upwards [scale (4*a) (pow_pos b 2),eventually_ge_atTop (1:ℕ)] with n h v
  have j : 0 ≤ log n := log_nonneg (by exact_mod_cast v)
  have l := mul_le_mul_of_nonneg_right h j
  let u := x*log n/2
  have g : 0 ≤ u := by unfold u; positivity
  have k : u ≤ exp u := by linarith only [add_one_le_exp u]
  have e : x*log n = u+u := by unfold u;ring
  rw [e,exp_add,←sq]
  refine le_trans ?_ (pow_le_pow_left₀ g k 2)
  unfold u
  linarith only [l]

lemma parameters (b : 0 < a) :
    ∃ d : ℕ, ∃ t : ℝ, 0 ≤ t ∧ (1+a)*exp (-t) ≤ a/2 ∧ 4 ≤ (d:ℝ)*a := by
  obtain ⟨d,h⟩ := exists_nat_gt (4/a)
  let z := 2*(1+a)/a
  have v : 1 ≤ z := (le_div_iff₀ b).2 (by linarith)
  have g : 0 < z := zero_lt_one.trans_le v
  refine ⟨d,log z,log_nonneg v,?_,((div_lt_iff₀ b).mp h).le⟩
  rw [exp_neg,exp_log g,← div_eq_mul_inv]
  apply (div_le_iff₀ g).mpr
  unfold z
  exact le_of_eq (by field_simp)
#print axioms scale
#print axioms above
#print axioms parameters
end Bounds1159
