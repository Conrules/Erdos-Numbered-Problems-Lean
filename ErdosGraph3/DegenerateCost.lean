import ErdosGraph3.DegenerateDouble

/-!
# Cost of forcing a blue clique of order 2^s

The exponent of two is bounded by
1 + (h+1)s + d s(s+3)/2
when the red graph has fewer than 2^h vertices.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}


def charge : ℕ → ℕ
  | 0 => 0
  | s+1 => charge s + (2+s)

def cost (s h d : ℕ) := 1+(h+1)*s+charge s*d

lemma charge_exact (s : ℕ) : 2*charge s = s*(s+3) := by
  induction s with
  | zero => simp [charge]
  | succ s ih => rw [charge]; nlinarith

lemma cost_exact (s h d : ℕ) : 2*cost s h d = 2+2*(h+1)*s+s*(s+3)*d := by
  unfold cost
  rw [mul_add,mul_add,←mul_assoc,←mul_assoc 2 (charge s),charge_exact]

lemma cost_next (s h d : ℕ) :
    cost (s+1) h d = h + (1 + cost s h d) + (2+s)*d := by
  unfold cost
  rw [charge]
  ring

theorem cost_bound (u : t+1 ≤ 2^h) (s d : ℕ) : price t d s ≤ 2^cost s h d := by
  induction s with
  | zero => simp [price,cost,charge]
  | succ s ih =>
    rw [price,cost_next,pow_add,pow_add,pow_add,pow_mul,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul u (by simpa using Nat.mul_le_mul_left 2 ih)) le_rfl

#print axioms charge_exact
#print axioms cost_exact
#print axioms cost_bound
end Bounds545.Sparse
