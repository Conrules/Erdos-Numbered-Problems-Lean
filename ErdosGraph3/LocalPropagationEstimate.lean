import ErdosGraph3.LocalPropagationScale

/-!
# A finite logarithmic formulation of lower exponents

Bounds below the limiting exponent absorb small orders in a
single additive constant. The converse retains the endpoint.
-/

noncomputable section
namespace Bounds667.Propagation
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

open Flags (Dense shrink)
variable {u v z C : ℝ}

open Bounds627.Scale (logs)
open scoped Topology

def Estimate (p q : ℕ) (u : ℝ) := ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
  log n ≤ u * log (H p q n) + C

theorem obtain_estimate (l : 0 < u) (h : 1/u < c p q) : Estimate p q u := by
  obtain ⟨N,f⟩ := eventually_atTop.1 (above h)
  refine ⟨log (N+2:ℕ),fun n i => ?_⟩
  have a : (1:ℝ) ≤ H p q n := by exact_mod_cast H_pos i
  have b : (1:ℝ) ≤ (↑(N+2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ N+2 by omega)
  rcases lt_or_ge n (N+2) with w|w
  · exact (log_le_log (show (0:ℝ) < n by exact_mod_cast i)
      (show (n:ℝ) ≤ (↑(N+2:ℕ):ℝ) by exact_mod_cast w.le)).trans
      (le_add_of_nonneg_left (mul_nonneg l.le (log_nonneg a)))
  have d := f n (by omega)
  have g : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  rw [ratio,div_lt_div_iff₀ l (log_pos g),one_mul,mul_comm _ u] at d
  exact d.le.trans (le_add_of_nonneg_right (log_nonneg b))

theorem exponent (l : 0 < u) (h : Estimate p q u) : 1/u ≤ c p q := by
  obtain ⟨C,f⟩ := h
  have z : Tendsto (fun n : ℕ => 1/u - (C/u)/log n) atTop (𝓝 (1/u)) := by
    simpa only [Pi.inv_apply,div_eq_mul_inv,mul_zero,sub_zero] using
      ((logs.inv_tendsto_atTop.const_mul (C/u)).const_sub (1/u))
  refine lower_limit z ?_
  filter_upwards [eventually_gt_atTop 1] with n i
  have g := log_pos (show (1:ℝ) < n by exact_mod_cast i)
  rw [ratio,le_div_iff₀ g,sub_mul,div_mul_cancel₀ _ g.ne',one_div,
    inv_mul_eq_div,← sub_div,div_le_iff₀ l]
  linarith only [f n i.le]

#print axioms obtain_estimate
#print axioms exponent
end Bounds667.Propagation
