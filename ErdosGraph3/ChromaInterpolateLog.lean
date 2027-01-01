import ErdosGraph3.ChromaInterpolateCenter
import ErdosGraph3.ChromaRamseyAll

/-!
# Normalization and the cost of a clique deficit

Write L(K) = c K 2^(K/2). For a short core we use the
ratio bound proved for problem 812. In the middle range
the elementary upper bound on R(K,K) is sufficient.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

def line (c : ℝ) (K : ℕ) := c*K*2^((K:ℝ)/2)

lemma log_line (u : 0 < c) (p : 0 < j) (l : j ≤ n)
    (q : c*n*2^((j:ℝ)/2+a) < z) : log (line c j) + a*log 2 < log z := by
  have f : line c j*2^a < z := by
    unfold line
    rw [mul_assoc (c*j),←rpow_add (by norm_num : (0:ℝ) < 2)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr l) u.le) (by positivity)) q
  have r := log_lt_log (by unfold line;positivity) f
  rwa [log_mul (by unfold line;positivity) (by positivity),log_rpow (by norm_num)] at r

lemma cap (k : ℕ) : log (diag (k+1)) ≤ 2*k*log 2 := by
  have u := power_cap (Nat.succ_pos k)
  rw [pow_succ'] at u
  have t : (diag (k+1):ℝ) ≤ 4^k := by exact_mod_cast Nat.le_of_mul_le_mul_left u (by decide)
  have l := log_le_log (Nat.cast_pos.mpr (positive k k)) t
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow,log_pow] at l
  norm_num at l
  exact l.trans_eq (by ring)

lemma excess (h : 1 ≤ c*((k+1:ℕ):ℝ)) :
    log (diag (k+1)) ≤ log (line c (k+1)) + 3*k/2*log 2 := by
  rw [line,log_mul (by linarith only [h] : c*((k+1:ℕ):ℝ) ≠ 0)
    (by positivity),log_rpow (by norm_num)]
  have t := log_nonneg h
  push_cast at t ⊢
  linarith only [cap k,t,log_pos (by norm_num : (1:ℝ) < 2)]

lemma combine (l : 0 < a) (p : 0 < z) (m : 0 < q)
    (h : log a + c < log z) (u : log q ≤ log z + 18*c ∨ log q ≤ log a + 19*c) :
    q*a^18 < z^19 := by
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul m.ne' (by positivity),log_pow,log_pow]
  norm_num
  rcases u with r|r <;> linarith only [r,h]

#print axioms log_line
#print axioms cap
#print axioms excess
#print axioms combine
end Bounds87.Dense
