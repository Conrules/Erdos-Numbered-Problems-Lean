import ErdosGraph3.ChromaRamseyWeight

/-!
# Erdős 87. A Ramsey bound at arbitrary linear order

For any fixed m the weight is positive and independent of
the chromatic number. The reference level is one quarter
of 2^(k/2), so the inequality interpolates between that
level and the actual diagonal Ramsey number.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

def level (k : ℕ) : ℝ := (2:ℝ)^((k:ℝ)/2)/4

lemma level_pos (k : ℕ) : 0 < level k := by unfold level;positivity

lemma level_log (k : ℕ) : log (level (k+1)) ≤ start k * log 2 := by
  have p : 1/(k+1:ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [level,log_div (by positivity) (by norm_num),log_rpow (by norm_num),
    show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  unfold start
  linarith only [mul_le_mul_of_nonneg_right p (log_pos (by norm_num : (1:ℝ) < 2)).le]

variable [Fintype V]

theorem linear_core (u : ¬ Bounds627.Paint G S k) (v : 64 ≤ m) (w : 4 * #S ≤ m*k)
    (p : 0 < G.cliqueNum) :
    level (k+1)*((diag (k+1):ℝ)/level (k+1))^weight m ≤ diagonalGraphRamsey G := by
  have l := level_pos (k+1)
  have d : 0 < (diag (k+1):ℝ) := Nat.cast_pos.mpr (positive k k)
  have r : 0 < (diagonalGraphRamsey G:ℝ) := Nat.cast_pos.mpr
    (p.trans_le ((Spencer.trivial_size p).trans (clique_lower le_rfl)))
  apply (log_le_log_iff (by positivity) r).mp
  rw [log_mul l.ne' (by positivity),log_rpow (by positivity),log_div d.ne' l.ne']
  have b := mul_le_mul_of_nonneg_left (level_log k) (sub_nonneg.mpr (weight_lt v).le)
  linarith only [b,linear_log u v w p]

theorem linear_bound (h : G.chromaticNumber = (k : ℕ∞)) (p : 0 < k) (v : 64 ≤ m)
    (w : 4 * Fintype.card V ≤ m*(k-1)) :
    level k*((diag k:ℝ)/level k)^weight m ≤ diagonalGraphRamsey G := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨S,g⟩ := critical h
  rw [Nat.succ_sub_one] at w
  exact linear_core g.1 v ((Nat.mul_le_mul_left 4 (card_le_univ _)).trans w)
    (nonempty_clique h p)

#print axioms level_log
#print axioms linear_core
#print axioms linear_bound
end Bounds87
