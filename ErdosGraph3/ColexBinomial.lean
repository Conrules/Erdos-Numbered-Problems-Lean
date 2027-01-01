import ErdosGraph3.ColexFinite

/-!
# Evaluating the exceptional-set cost

Tilt the binomial bound at 64. For k at most n/64 and
order at most 4n/3 each binomial factor is at most
2^(n/8). We keep the additive term n separately.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open RamseyGaps.Trace

lemma binom_small (a : k ≤ m) (s : 64*k ≤ n) (t : 3*m ≤ 4*n) :
    (m.choose k:ℝ) ≤ 2^((n:ℝ)/8) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le a
  refine (tilted_choose (by norm_num : (0:ℝ) < 64) k b).trans ?_
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_pow,log_pow,log_rpow (by norm_num)]
  have e : log (1+64) = 6 * log 2 + log (1+64⁻¹) := by
    rw [show (1:ℝ)+64 = 2^6*(1+64⁻¹) by norm_num,
      log_mul (by positivity) (by positivity),log_pow]
    norm_num
  have l : log (1+64⁻¹) ≤ log 2 * (3/128) := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1+64⁻¹),log_two_gt_d9]
  have j : 64*(k:ℝ) ≤ n := by exact_mod_cast s
  have v : 3*((k:ℝ)+b) ≤ 4*n := by exact_mod_cast t
  have q := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ (k:ℝ)+b by positivity),
    mul_le_mul_of_nonneg_left j q,mul_le_mul_of_nonneg_left v q]

lemma cost_small (s : 64*r ≤ n) (t : 64*f ≤ n) :
    (cost n r f:ℝ) ≤ n + 2^((n:ℝ)/4) := by
  have h := mul_le_mul (binom_small (m := n) (by omega) s (by omega))
    (binom_small (m := n+2*f) (by omega) t (by omega)) (by positivity) (by positivity)
  rw [←Real.rpow_add (by norm_num),show (n:ℝ)/8+n/8=n/4 by ring] at h
  unfold cost
  push_cast
  exact add_le_add le_rfl h

#print axioms binom_small
#print axioms cost_small
end Bounds545
