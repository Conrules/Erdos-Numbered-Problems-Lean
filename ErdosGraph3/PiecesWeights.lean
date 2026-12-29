import ErdosGraph3.PiecesRed

/-!
# Keeping two different terminal estimates

L is a Ramsey bound for the undeleted red subgraph against H.
B is a quadratic price for the full red graph. Combining them
without replacing L by a linear expression also works for
subquadratic estimates with a logarithmic saving.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {i L B n d t : ℕ}

def value (L B i : ℕ) := L^(2^i)*B^(3^i-2^i)
def Room (L B i n : ℕ) := value L B i ≤ n^(3^i)

lemma value_step (L B i : ℕ) : value L B (i+1) = B^(3^i)*(value L B i)^2 := by
  have h : (2:ℕ)^i ≤ 3^i := Nat.pow_le_pow_left (by decide) _
  have e : (3:ℕ)^(i+1)-2^(i+1) = 3^i + (3^i-2^i)*2 := by
    rw [pow_succ,pow_succ]
    omega
  unfold value
  rw [e,pow_succ 2 i,pow_add,mul_pow,← pow_mul,← pow_mul]
  ac_rfl

lemma Room.base : Room L B 0 n ↔ L ≤ n := by simp [Room,value]

lemma Room.lower (a : t ≤ L) (b : t ≤ B) (s : Room L B i n) : t ≤ n := by
  apply root_order (show 0 < (3:ℕ)^i by positivity)
  have e : (2:ℕ)^i ≤ 3^i := Nat.pow_le_pow_left (by decide) _
  calc
    t^(3^i) = t^(2^i)*t^(3^i-2^i) := by rw [← pow_add,Nat.add_sub_of_le e]
    _ ≤ value L B i := Nat.mul_le_mul (Nat.pow_le_pow_left a _) (Nat.pow_le_pow_left b _)
    _ ≤ _ := s

lemma Room.down (h : Room L B (i+1) n) (p : 0 < B) (sq : n^3 ≤ B*d^2) :
    Room L B i d := by
  apply root_order (by decide : 0 < 2)
  apply le_of_mul_le_mul_left _ (Nat.pow_pos (n := 3^i) p)
  calc
    _ = value L B (i+1) := (value_step _ _ _).symm
    _ ≤ n^(3^(i+1)) := h
    _ = (n^3)^(3^i) := by rw [pow_succ',pow_mul]
    _ ≤ (B*d^2)^(3^i) := Nat.pow_le_pow_left sq _
    _ = _ := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm 2 (3^i)]

#print axioms value_step
#print axioms Room.base
#print axioms Room.lower
#print axioms Room.down
end Bounds568
