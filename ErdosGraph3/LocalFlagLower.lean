import ErdosGraph3.LocalFlagPeel

/-!
# A lower exponent at each triangular threshold

For q exceeding choose(t,2), a test on t+d vertices gives
clique exponent at least 1/d. This is uniform in n.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

open Bounds627.Scale (logs)
open scoped Topology

theorem H_power (w : t.choose 2 < q) (l : 1 ≤ d) (i : 1 ≤ n) :
    n ≤ (t+1)*(2*H (t+d) q n)^d := by
  rcases lt_or_ge (H (t+d) q n) n with r|r
  · obtain ⟨G,h,g⟩ := H_witness r
    have a : Dense G univ (t+d) q := by
      intro A _ e
      rw [card_edges]
      exact h _ e
    simpa only [card_univ,Fintype.card_fin] using power w (H_pos i) g a
  have a : n ≤ (2*H (t+d) q n)^1 := by rw [pow_one];omega
  exact (a.trans (Nat.pow_le_pow_right (by omega) l)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

def loss (t d : ℕ) := log (((t:ℝ)+1)*2^d) / d

lemma lower_ratio (w : t.choose 2 < q) (l : 1 ≤ d) (i : 1 < n) :
    1/(d:ℝ) - loss t d / log n ≤ ratio (t+d) q n := by
  have b : 1 < (n:ℝ) := by exact_mod_cast i
  have a := log_pos b
  have u : 0 < (d:ℝ) := by exact_mod_cast l
  have j : (0:ℝ) < H (t+d) q n := by exact_mod_cast H_pos i.le
  have r : (n:ℝ) ≤ ((t:ℝ)+1)*2^d*(H (t+d) q n:ℝ)^d := by
    rw [mul_assoc,← mul_pow]
    exact_mod_cast H_power w l i.le
  have h := log_le_log (zero_lt_one.trans b) r
  rw [log_mul (by positivity) (by positivity),log_pow] at h
  rw [ratio,loss,le_div_iff₀ a,sub_mul,div_mul_cancel₀ _ a.ne',
    one_div,inv_mul_eq_div,← sub_div,div_le_iff₀ u]
  linarith only [h]

lemma left_limit (t d : ℕ) :
    Tendsto (fun n : ℕ => 1/(d:ℝ) - loss t d / log n) atTop (𝓝 (1/(d:ℝ))) := by
  simpa only [Pi.inv_apply,div_eq_mul_inv,mul_zero,sub_zero] using
    ((logs.inv_tendsto_atTop.const_mul (loss t d)).const_sub (1/(d:ℝ)))

theorem lower (w : t.choose 2 < q) (l : 1 ≤ d) :
    1/(d:ℝ) ≤ c (t+d) q :=
  lower_limit (left_limit t d)
    ((eventually_gt_atTop 1).mono fun _ i => lower_ratio w l i)

#print axioms H_power
#print axioms lower_ratio
#print axioms left_limit
#print axioms lower
end Bounds667.Flags
