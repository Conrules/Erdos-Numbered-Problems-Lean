import ErdosGraph3.GapDensityShare

/-!
# Erdős 812: a 2.76 percent gain on more than a tenth of the steps

For every n ≥ 1, more than one tenth of k = 1,…,n
satisfy R(k+1) > 1.0276 R(k). This proves a positive
density statement. The question for all sufficiently
large indices is open.
-/

noncomputable section
namespace RamseyGaps.Density
open Finset SimpleGraph Real Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

variable {c C : ℝ}

lemma tenth_rate : 1/10 < fraction (2569/2500) := by
  have h : (0:ℝ) < 2569/2500 := by norm_num
  have u : (2569/2500:ℝ) < √2 :=
    lt_sqrt_of_sq_lt (by norm_num)
  have l := room h u
  have a : (576/23:ℝ)*(2569/2500)^9 < 2^5 := by norm_num
  have w := log_lt_log (by positivity) a
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at w
  push_cast at w
  rw [fraction,lt_div_iff₀ (sub_pos.mpr (l.1.trans l.2))]
  linarith only [w]

theorem tenth (p : 1 ≤ n) : n < 10 * #(jumps (2569/2500) n) := by
  have a := density p (by norm_num : (0:ℝ) < 2569/2500)
    (lt_sqrt_of_sq_lt (by norm_num))
  have r := mul_le_mul_of_nonneg_left tenth_rate.le (Nat.cast_nonneg (α := ℝ) n)
  have e : (n:ℝ) < 10 * (#(jumps (2569/2500) n):ℝ) := by linarith only [a,r]
  exact_mod_cast e

theorem erdos_812_positive_share (p : 1 ≤ n) :
    n < 10 * #((Icc 1 n).filter (fun k => 2569 * diag k < 2500 * diag (k+1))) := by
  refine lt_of_lt_of_le (tenth p) (Nat.mul_le_mul_left _ ?_)
  have s : (jumps (2569/2500) n).image (·+1) ⊆
      (Icc 1 n).filter (fun k => 2569 * diag k < 2500 * diag (k+1)) := by
    intro k i
    obtain ⟨a,j,rfl⟩ := mem_image.mp i
    obtain ⟨b,h⟩ := mem_filter.mp j
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,mem_range.mp b⟩,?_⟩
    have v : 2569 * (diag (a+1):ℝ) < 2500 * diag (a+2) := by linarith only [h]
    exact_mod_cast v
  have e := card_le_card s
  rwa [card_image_of_injective _ (fun _ _ v => Nat.add_right_cancel v)] at e
#print axioms tenth
#print axioms erdos_812_positive_share
end RamseyGaps.Density
