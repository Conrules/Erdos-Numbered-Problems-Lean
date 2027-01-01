import ErdosGraph3.ChromaRamseyCoreGain

/-!
# Erdős 87. The size range up to three halves

The exponent 1/29 of the actual clique Ramsey number
comes from the separator and clique-deficit estimates.
The other 28/29 of the bound comes from the first moment.
An edge bound can replace the order restriction.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

variable [Fintype V]

theorem twenty_nine (w : G.chromaticNumber = ((k+1:ℕ):ℕ∞)) (h : Critical G S k)
    (u : 2 * #S ≤ 3*k) :
    (diag (k+1):ℝ) * 2^(14*(k:ℝ) - 28/(k+1)) ≤ (diagonalGraphRamsey G:ℝ)^29 := by
  have a : 2*(#S:ℝ) ≤ 3*k := by exact_mod_cast u
  have z := core_gain (a := 1/3) w h (by norm_num) (by linarith only [a])
  have t : 0 < (diag (k+1):ℝ) := Nat.cast_pos.mpr (positive k k)
  have v : 0 < (diagonalGraphRamsey G:ℝ) :=
    Nat.cast_pos.mpr ((Nat.zero_lt_of_lt h.long).trans_le ((card_le_univ S).trans (order G)))
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul t.ne' (by positivity),log_rpow (by norm_num),log_pow]
  unfold baseLog at z
  rw [show (28:ℝ)/((k:ℝ)+1) = 28*(1/(k+1:ℝ)) by ring]
  norm_num at z ⊢
  linarith only [z]

theorem erdos_87_half_more (w : G.chromaticNumber = ((k+1:ℕ):ℕ∞))
    (r : 2 * Fintype.card V ≤ 3*k ∨ 0 < k ∧ 4 * #G.edgeFinset ≤ 3*k^2) :
    (diag (k+1):ℝ) * 2^(14*(k:ℝ) - 28/(k+1)) ≤ (diagonalGraphRamsey G:ℝ)^29 := by
  obtain ⟨S,h⟩ := critical w
  apply twenty_nine w h
  rcases r with r|⟨p,t⟩
  · have := card_le_univ S
    omega
  apply Nat.le_of_mul_le_mul_right _ p
  linarith only [t,h.total]

#print axioms twenty_nine
#print axioms erdos_87_half_more
end Bounds87
