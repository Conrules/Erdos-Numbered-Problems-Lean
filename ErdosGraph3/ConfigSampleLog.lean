import ErdosGraph3.ConfigAnswer
import ErdosGraph3.SparseRankAsymptotic

/-!
# Erdős 1157: a logarithmic factor at nonintegral slopes

For v = r+b, s = a+1 and a not dividing b, apply
the sparse family theorem to obtain a factor of
(log n)^(1/a) over n^(r−b/a). There is no requirement
that a and b be coprime. The constant is explicit.
See also arXiv:1902.05903 and arXiv:2212.10542.
-/

noncomputable section
namespace Bounds1157.Sample
open Finset Filter Bounds766
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t v : ℕ} {ε c p : ℝ}

lemma excludes (ha : 0 < a) (u : Rank.Strict a b r (r+b) H) : Avoid H (r+b) (a+1) := by
  intro F i j
  by_contra! t
  have v := u.excludes ha i t
  omega

theorem log_lower (ha : 0 < a) (hb : 0 < b) (d : ¬ a ∣ b) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^((r:ℝ)-(b:ℝ)/a)*(Real.log n)^((a:ℝ)⁻¹) ≤
        Rank.loss a b r * ex n r (r+b) (a+1) := by
  filter_upwards [Rank.sparse_family ha hb d r] with n w
  obtain ⟨I,i,h,q⟩ := w
  have p : Bounds1157.Uniform I r := (all_uniform n r).sub i
  exact q.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_ex p (excludes ha h)))
    (Rank.loss_pos ha b r).le)

theorem gain (ha : 0 < a) (hb : 0 < b) (d : ¬ a ∣ b) (r : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^((r:ℝ)-(b:ℝ)/a)*(Real.log n)^((a:ℝ)⁻¹) ≤
        (ex n r (r+b) (a+1):ℝ) := by
  have y := Rank.loss_pos ha b r
  refine ⟨_,inv_pos.mpr y,?_⟩
  filter_upwards [log_lower ha hb d r] with n w
  rw [mul_assoc,inv_mul_le_iff₀ y]
  exact w

theorem beats_power (ha : 0 < a) (hb : 0 < b) (d : ¬ a ∣ b) (r : ℕ) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M*(n:ℝ)^((r:ℝ)-(b:ℝ)/a) < (ex n r (r+b) (a+1):ℝ) := by
  have g : Tendsto (fun n : ℕ => (Real.log n)^((a:ℝ)⁻¹)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < (a:ℝ)⁻¹)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [log_lower ha hb d r,g.eventually (eventually_gt_atTop (Rank.loss a b r*M)),
    eventually_gt_atTop 0] with n w j hn
  apply (mul_lt_mul_iff_right₀ (Rank.loss_pos ha b r)).mp
  apply lt_of_lt_of_le _ w
  rw [← mul_assoc,mul_comm]
  exact mul_lt_mul_of_pos_left j (by positivity)

#print axioms excludes
#print axioms log_lower
#print axioms gain
#print axioms beats_power
end Bounds1157.Sample
