import ErdosGraph3.DegenerateSubset

/-!
# An explicit cutoff for disconnected pieces

If s is the binary length of 3n and n ≥ 524288, the cost
of handling degeneracy floor(sqrt(2n)) fits in n/2.
All numerical comparisons are in the natural numbers.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}


lemma quartic (p : 22 ≤ s) : 12*(s+2)^4 ≤ 2^s := by
  induction s, p using Nat.le_induction with
  | base => norm_num
  | succ s p ih =>
    have a : (s+1+2)^4 ≤ 2*(s+2)^4 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p
      ring_nf
      omega
    rw [pow_succ 2 s]
    omega

lemma room (p : 524288 ≤ n) (h : 2^s ≤ 6*n) :
    2*(s*(s+3)+3) ≤ Nat.sqrt (2*n) := by
  apply Nat.le_sqrt'.mpr
  by_cases b : 22 ≤ s
  · have a := Nat.pow_le_pow_left (show 2*(s*(s+3)+3) ≤ 2*(s+2)^2 by nlinarith) 2
    refine a.trans ?_
    rw [mul_pow,←pow_mul]
    have w := quartic b
    norm_num
    omega
  have a := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
    (Nat.mul_le_mul (by omega : s ≤ 21) (by omega : s+3 ≤ 24)) 3)) 2
  exact a.trans (by norm_num; omega)

theorem fits (p : 524288 ≤ n) (h : 2^s ≤ 6*n) :
    2*cost s s (Nat.sqrt (2*n)) ≤ n := by
  rw [cost_exact]
  have a := room p h
  have b : (Nat.sqrt (2*n))^2 ≤ 2*n := Nat.le_sqrt'.mp le_rfl
  have e : 2+2*(s+1)*s ≤ 3*Nat.sqrt (2*n) := by nlinarith only [a,Nat.zero_le s]
  nlinarith only [e,b,Nat.mul_le_mul_right (Nat.sqrt (2*n)) a]

def bits (n : ℕ) := Nat.log 2 (3*n)+1

lemma bits_lt (n : ℕ) : 3*n < 2^bits n := Nat.lt_pow_succ_log_self (by decide) _

theorem automatic (p : 524288 ≤ n) :
    2*cost (bits n) (bits n) (Nat.sqrt (2*n)) ≤ n := by
  apply fits p
  unfold bits
  rw [pow_succ]
  have := Nat.pow_log_le_self 2 (by omega : 3*n ≠ 0)
  omega

#print axioms quartic
#print axioms room
#print axioms fits
#print axioms bits_lt
#print axioms automatic
end Bounds545.Sparse
