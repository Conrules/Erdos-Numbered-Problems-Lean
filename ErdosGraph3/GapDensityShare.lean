import ErdosGraph3.GapDensityJumps

/-!
# A lower density for every factor below the square root of two

For every positive c < √2, the proportion of the first
n ratios exceeding c is strictly larger than the stated
positive fraction, for every n ≥ 1.
-/

noncomputable section
namespace RamseyGaps.Density
open Finset SimpleGraph Real Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

variable {c C : ℝ}

lemma per_step (p : 1 ≤ n) :
    (n:ℝ) * (log 2/2 - log c) + log 2/2 ≤
      (#(jumps c n):ℝ) * (log (576/23) - log c) := by
  linarith only [accumulate (c := c) n,logarithmic p]

def fraction (c : ℝ) := (log 2/2 - log c) / (log (576/23) - log c)

lemma room (h : 0 < c) (u : c < √2) :
    log c < log 2/2 ∧ log 2/2 < log (576/23) := by
  rw [←log_sqrt (by norm_num)]
  refine ⟨log_lt_log h u,log_lt_log (by positivity) ?_⟩
  exact (sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

lemma fraction_pos (h : 0 < c) (u : c < √2) : 0 < fraction c := by
  have l := room h u
  exact div_pos (sub_pos.mpr l.1) (sub_pos.mpr (l.1.trans l.2))

theorem density (p : 1 ≤ n) (h : 0 < c) (u : c < √2) :
    (n:ℝ) * fraction c < (#(jumps c n):ℝ) := by
  have l := room h u
  rw [fraction,←mul_div_assoc,div_lt_iff₀ (sub_pos.mpr (l.1.trans l.2))]
  linarith only [per_step (c := c) p,log_pos (show (1:ℝ) < 2 by norm_num)]
#print axioms fraction_pos
#print axioms density
end RamseyGaps.Density
