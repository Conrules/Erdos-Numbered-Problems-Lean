import ErdosGraph3.SparseRankGraph
import ErdosGraph3.ForcingStrict

/-!
# Erdős 766. A uniform lower bound in the whole requested range

With b=k−2 and a=l−1, both versions are bounded below up to
a constant by n^(2−b/a) times (log n)^(1/a). For the variable
threshold we may first subtract one. The loss depends only on
k and l and is explicit.
-/

noncomputable section
namespace Bounds766.Rank
open Finset Bounds766.Occupancy
open scoped Classical

open SimpleGraph Filter Bounds766.Growth
open scoped ENat

variable {a b r k l n m s t u v C : ℕ}

theorem lower (hb : 0 < b) (ab : b < a) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^((2:ℝ)-(b:ℝ)/a)*(Real.log n)^((a:ℝ)⁻¹) ≤
      loss a b 2*((forcingNumber n (2+b) (a+1)-1 : ℕ):ℝ) := by
  have ha := hb.trans ab
  have d : ¬a ∣ b := fun h => ab.not_ge (Nat.le_of_dvd hb h)
  filter_upwards [sparse_family ha hb d 2] with n w
  obtain ⟨I,i,h,m⟩ := w
  have f := h.host ha i
  rw [Nat.cast_ofNat] at m
  exact m.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show #I ≤ forcingNumber n (2+b) (a+1)-1 by omega)) (loss_pos ha b 2).le)

theorem erdos_766_lower (kl : k < l) (h : l ≤ k^2/4) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^((2:ℝ)-((k-2:ℕ):ℝ)/(l-1:ℕ))*(Real.log n)^(((l-1:ℕ):ℝ)⁻¹) ≤
        loss (l-1) (k-2) 2 * ((forcingNumber n k l-1:ℕ):ℝ) ∧
      forcingNumber n k l-1 ≤ fixed n k l := by
  have hk : 2 < k := by
    by_contra! u
    interval_cases k <;> norm_num at h <;> omega
  have w := lower (show 0 < k-2 by omega) (show k-2 < l-1 by omega)
  rw [show 2+(k-2) = k by omega,show l-1+1 = l by omega] at w
  filter_upwards [w] with n t
  obtain ⟨H,_,v⟩ := minimum n (h.trans (quarter k))
  rw [fixed,← v,ENat.toNat_natCast]
  exact ⟨t,by exact_mod_cast (variable_le_fixed n k l).trans v.ge⟩

theorem exceeds_power (hb : 0 < b) (ab : b < a) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M*(n:ℝ)^((2:ℝ)-(b:ℝ)/a) <
      ((forcingNumber n (2+b) (a+1)-1 : ℕ):ℝ) := by
  have ha := hb.trans ab
  have g : Tendsto (fun n : ℕ => (Real.log n)^((a:ℝ)⁻¹)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < (a:ℝ)⁻¹)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [lower hb ab,g.eventually (eventually_gt_atTop (loss a b 2*M)),
    eventually_gt_atTop 0] with n w j hn
  apply (mul_lt_mul_iff_right₀ (loss_pos ha b 2)).mp
  apply lt_of_lt_of_le _ w
  rw [← mul_assoc,mul_comm]
  exact mul_lt_mul_of_pos_left j (by positivity)

#print axioms lower
#print axioms erdos_766_lower
#print axioms exceeds_power
end Bounds766.Rank
