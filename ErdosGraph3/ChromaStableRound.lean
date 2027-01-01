import ErdosGraph3.ChromaStableBase

/-!
# Choosing the independent set size

The integer r is chosen slightly above the ratio of
the order n to the palette size k before rounding down.
This keeps both the shortage from r(k+z) and the margin
below (r+1)k under control.
-/

noncomputable section
namespace Bounds87.Stable
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B U X Y J : Finset V}
  {x y : V} {k p n m t c d D r b a i j q z M h : ℕ}

lemma rounding (v : 64 ≤ M) (u : 0 < z) (h : M^3*z ≤ k) (l : n ≤ M^4*z) :
    ∃ r : ℕ, r+1 ≤ 2*M ∧ r*k ≤ n+4*M*z ∧ n+(r+2)*z < (r+1)*k := by
  have pm : 0 < M := by omega
  have pk : 0 < k := lt_of_lt_of_le (by positivity) h
  let r := (n+4*M*z)/k
  have a : r = (n+4*M*z)/k := rfl
  have i : r*k ≤ n+4*M*z := by rw [a];exact Nat.div_mul_le_self _ _
  have j : n+4*M*z < (r+1)*k := by
    rw [mul_comm (r+1) k, a]
    exact Nat.lt_mul_div_succ _ pk
  have y : 4*M < M^4 := by
    have w := Nat.pow_le_pow_right pm (show 2 ≤ 4 by decide)
    nlinarith only [w,v]
  have b : r < 2*M := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le k)
    linarith only [Nat.mul_le_mul_left (2*M) h,i,l,Nat.mul_lt_mul_of_pos_right y u]
  refine ⟨r,b,i,lt_of_le_of_lt ?_ j⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right z (by omega : r+2 ≤ 4*M)) _

lemma reserve (v : 64 ≤ M) (h : M^3*z ≤ k) (w : r+1 ≤ 2*M) :
    (r+1)*(8*M*z) + z ≤ k := by
  have pm : 0 < M := by omega
  have i : 16*M^2+1 ≤ M^3 := by
    nlinarith only [Nat.mul_le_mul_right (M^2) v,show 1 ≤ M^2 from Nat.one_le_pow _ _ pm]
  linarith only [Nat.mul_le_mul_right (8*M*z) w,Nat.mul_le_mul_right z i,h]

lemma exception (v : 64 ≤ M) (w : r+1 ≤ 2*M) (a : ℕ) :
    (r+1)*(M^4*a) + M^4*a ≤ M^6*a := by
  have t : r+2 ≤ M^2 := by nlinarith
  linarith only [Nat.mul_le_mul_right (M^4*a) t]

#print axioms rounding
#print axioms reserve
#print axioms exception
end Bounds87.Stable
