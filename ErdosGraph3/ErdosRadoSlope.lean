import ErdosGraph3.ErdosRadoMajorant

/-!
# Linear slopes and the quantitative statement of Erdős 564

Keep track of both changes of base when taking the two logarithms.
An arbitrary additive loss can be absorbed by decreasing a strictly
positive slope.
-/

noncomputable section
namespace Bounds562.Rado
open Finset Bounds86
open scoped Classical

open Filter Real Topology
variable {i j k m n r : ℕ} {x y a b d : ℝ}

open Asymptotics

def Slope (r : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, c*k ≤ L r k

def Double : Prop := ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
  (2:ℝ) ^ (2:ℝ) ^ (c*k) ≤ R 3 k

lemma absorb (p : 0 < a) (b : ℝ) : ∀ᶠ k : ℕ in atTop, b ≤ a*k := by
  obtain ⟨m,h⟩ := exists_nat_gt (b/a)
  filter_upwards [eventually_ge_atTop m] with k i
  rw [mul_comm,←div_le_iff₀ p]
  exact h.le.trans (Nat.cast_le.mpr i)

theorem theta_iff (p : 3 ≤ r) :
    ((fun k => log^[r-1] (R r k)) =Θ[atTop] (fun k : ℕ => (k:ℝ))) ↔ Slope r := by
  constructor
  · intro g
    obtain ⟨c,h,u⟩ := isBigO_iff'.mp g.2
    refine ⟨1/c,by positivity,?_⟩
    filter_upwards [u,(L_top r).eventually (eventually_ge_atTop 0)] with k i j
    change ‖(k:ℝ)‖ ≤ c * ‖L r k‖ at i
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg j] at i
    rw [one_div,inv_mul_le_iff₀ h]
    exact i
  rintro ⟨c,h,u⟩
  refine ⟨upper_562 p,IsBigO.of_bound c⁻¹ ?_⟩
  filter_upwards [u,(L_top r).eventually (eventually_ge_atTop 0)] with k i j
  change ‖(k:ℝ)‖ ≤ c⁻¹ * ‖L r k‖
  rwa [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg j,le_inv_mul_iff₀ h]

lemma double_iff (h : 1 < k) (x : ℝ) :
    (2:ℝ)^(2:ℝ)^x ≤ R 3 k ↔ x*log 2+log (log 2) ≤ L 3 k := by
  have v : 0 < R 3 k := (by omega : 0 < k).trans_le (size_le 3 k)
  have l := log_pos (show (1:ℝ) < 2 by norm_num)
  rw [←log_le_log_iff (by positivity) (by positivity),log_rpow (by norm_num),
    ←log_le_log_iff (by positivity) (positive 3 h),log_mul (by positivity) l.ne',
    log_rpow (by norm_num)]
  rfl

#print axioms theta_iff
#print axioms double_iff
end Bounds562.Rado
