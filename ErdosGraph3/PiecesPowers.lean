import ErdosGraph3.PiecesCore

/-!
# The powers from successive core restrictions

The sufficient order condition at level i is n^(3ⁱ) ≥ K^(2·3ⁱ−2ⁱ).
When n³ ≤ K² d², it implies the preceding condition at order d.
This writes the exponent 2−(2/3)ⁱ using integers throughout.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {i K n d : ℕ}

def exponent (i : ℕ) := 2*3^i - 2^i

def Scale (K i n : ℕ) := K^(exponent i) ≤ n^(3^i)

lemma exponent_step (i : ℕ) :
    exponent (i+1) = 2*3^i + exponent i * 2 := by
  have a : 2^i ≤ 3^i := Nat.pow_le_pow_left (by decide) _
  unfold exponent
  rw [pow_succ,pow_succ]
  omega

lemma Scale.base : Scale K 0 n ↔ K ≤ n := by
  simp [Scale,exponent]

lemma Scale.lower (h : Scale K i n) (p : 0 < K) : K ≤ n := by
  apply root_order (show 0 < (3:ℕ)^i by positivity)
  have a : 2^i ≤ 3^i := Nat.pow_le_pow_left (by decide) _
  exact (Nat.pow_le_pow_right p (show 3^i ≤ exponent i by unfold exponent; omega)).trans h

lemma Scale.down (h : Scale K (i+1) n) (p : 0 < K) (sq : n^3 ≤ K^2*d^2) :
    Scale K i d := by
  apply root_order (by decide : 0 < 2)
  apply le_of_mul_le_mul_left _ (Nat.pow_pos (n := 2*3^i) p)
  calc
    _ = K^(exponent (i+1)) := by rw [exponent_step,pow_add,pow_mul K (exponent i)]
    _ ≤ n^(3^(i+1)) := h
    _ = (n^3)^(3^i) := by rw [pow_succ',pow_mul]
    _ ≤ (K^2*d^2)^(3^i) := Nat.pow_le_pow_left sq _
    _ = _ := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm 2 (3^i),pow_mul]; ring

#print axioms exponent_step
#print axioms Scale.base
#print axioms Scale.lower
#print axioms Scale.down
end Bounds568
