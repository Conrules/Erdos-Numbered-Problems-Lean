import ErdosGraph3.LocalFlagWeight

/-!
# The total cost of the initial state

The product potential is at most two to the intended tuple
length. Each unmarked step reduces it by at least the number
of flags in the full incidence system.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

variable {X : Type} [Fintype X] {S T : State X} {x y n j q N L : ℕ}

def length (q L : ℕ) := 4096*q*(L+1)^4

def choices (N L : ℕ) := 130*N*(L+1)+1

lemma remain_le (S : State X) (w : Fintype.card X ≤ 2^L) (j : ℕ) :
    remain S j + 1 ≤ 2^(2*(L+1)) := by
  have v : #(level S j) ≤ 2^L := (card_le_univ _).trans w
  have a := (remain_bound S j w).trans (Nat.mul_le_mul v (Nat.lt_two_pow_self (n := L)))
  have b : 0 < 2^L*2^L := by positivity
  rw [two_mul (L+1),show L+1+(L+1)=L+L+2 by omega,pow_add,pow_add 2 L L]
  norm_num
  omega

theorem weight_bound (S : State X) (q : ℕ) (w : Fintype.card X ≤ 2^L) :
    weight q L S ≤ 2^length q L := by
  have a := Finset.prod_le_prod' (s := range (L+1))
    (fun i _ => Nat.pow_le_pow_left (remain_le S w i) (pressure q L))
  rw [prod_const,card_range,← pow_mul,← pow_mul] at a
  refine a.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)
  unfold length pressure
  ring_nf
  omega

namespace Board
variable (B : Board X q N)

theorem charge (w : N ≤ 2^L) {f : B.Flag}
    (a : f ∈ B.eligible S) (v : f ∉ B.marked S L) :
    Fintype.card B.Flag * weight q L (B.update S f) ≤ weight q L S := by
  obtain ⟨j,u,d⟩ := B.decay w a v
  have t := B.flag_size.trans (Nat.pow_le_pow_left w 2)
  rw [← pow_mul,mul_comm L 2] at t
  exact (Nat.mul_le_mul_right _ t).trans (weight_drop (B.update_sub S f) u d)

end Board

#print axioms remain_le
#print axioms weight_bound
#print axioms Board.charge
end Bounds667.Flags
