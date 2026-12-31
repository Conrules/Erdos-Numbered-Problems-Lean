import ErdosGraph3.RatioPascalStep

/-!
# A Lipschitz bound on the logarithmic scale

Changing the radius by d changes log P by at most 4d.
-/

noncomputable section
namespace Bounds627.Pascal
open Finset SimpleGraph Real Filter RamseyGaps Bounds627
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

lemma log_step (k : ℕ) : log (P (k+1)) ≤ log (P k) + 4 := by
  have b : log 42 < 4 := by
    have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (by linarith only [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 4
    rw [←exp_nat_mul] at t
    norm_num at t
    exact (log_lt_iff_lt_exp (by norm_num)).mpr (by linarith only [t])
  have l : (P (k+1):ℝ) ≤ (P k:ℝ)*42 := by
    rw [mul_comm]
    exact_mod_cast ratio k
  have q := log_le_log (Nat.cast_pos.mpr (P_pos _)) l
  rw [log_mul (Nat.cast_pos.mpr (P_pos _)).ne' (by norm_num)] at q
  linarith only [q,b]

theorem log_increment (h : n ≤ m) :
    log (P m) ≤ log (P n) + 4*((m:ℝ)-n) := by
  induction m,h using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [Nat.cast_succ]
    linarith only [ih,log_step m]
#print axioms log_step
#print axioms log_increment
end Bounds627.Pascal
