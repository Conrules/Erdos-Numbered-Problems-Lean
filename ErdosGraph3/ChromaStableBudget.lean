import ErdosGraph3.ChromaStableRound

/-!
# Paying for repeated decreases of the order

A palette decrease by M⁴a adds that quantity to the
allowable average-degree surplus. Multiplying the error
budget by M⁶ pays for both effects.
-/

noncomputable section
namespace Bounds87.Stable
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B U X Y J : Finset V}
  {x y : V} {k p n m t c d D r b a i j q z M h : ℕ}

def fee (M i : ℕ) := (M^6)^i

lemma fee_pos (v : 64 ≤ M) (i : ℕ) : 0 < fee M i := by
  have : 0 < M := by omega
  unfold fee
  positivity

lemma fee_next (v : 64 ≤ M) (i a : ℕ) : M^6*a ≤ fee M (i+1)*a := by
  unfold fee
  apply Nat.mul_le_mul_right
  have : 0 < M := by omega
  simpa using Nat.pow_le_pow_right (by positivity : 0 < M^6)
    (Nat.succ_le_succ (Nat.zero_le i))

lemma room (v : 64 ≤ M) : 1+2*M^4 ≤ M^6 := by
  have a : 3 ≤ M^2 := by nlinarith
  have pm : 0 < M := by omega
  have b : 1 ≤ M^4 := Nat.one_le_pow _ _ pm
  linarith only [b,Nat.mul_le_mul_right (M^4) a]

lemma fee_step (v : 64 ≤ M) (i a : ℕ) :
    M^4*a + fee M i*(a+M^4*a) ≤ fee M (i+1)*a := by
  have q : 1 ≤ fee M i := fee_pos v i
  have t := Nat.mul_le_mul_right (M^4*a) q
  have b := Nat.mul_le_mul_right (fee M i*a) (room v)
  rw [show fee M (i+1) = fee M i * M^6 from pow_succ _ _]
  linarith only [t,b]

def factor (M : ℕ) := 4*M^3 * fee M (M^4)

lemma factor_pos (v : 64 ≤ M) : 0 < factor M := by
  have p : 0 < M := by omega
  exact Nat.mul_pos (by positivity) (fee_pos v _)

#print axioms fee_next
#print axioms fee_step
#print axioms factor_pos
end Bounds87.Stable
