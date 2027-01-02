import ErdosGraph3.LocalFlagDecay

/-!
# A product of integer potentials

A fixed power amplifies a fractional loss into a factor
of at least two. This avoids a separate enumeration of the
positions at which unmarked extensions occur.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

variable {X : Type} [Fintype X] {S T : State X} {x y n j q L : ℕ}

lemma bernoulli (x y n : ℕ) : x^n * x + n*y*x^n ≤ (x+y)^n*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ (x+y)]
    linarith only [Nat.mul_le_mul_right (x+y) ih, Nat.zero_le (n*y*x^n*y)]

lemma doubling (v : 0 < x) (w : x ≤ n*y) : 2*x^n ≤ (x+y)^n := by
  apply Nat.le_of_mul_le_mul_right _ v
  linarith only [bernoulli x y n,Nat.mul_le_mul_right (x^n) w]

def pressure (q L : ℕ) := 8*q*(L+1)*(2*L)

def weight (q L : ℕ) (S : State X) :=
  ∏ i ∈ range (L+1), (remain S i + 1) ^ pressure q L

theorem weight_pos (q L : ℕ) (S : State X) : 0 < weight q L S :=
  Finset.prod_pos fun _ _ => by positivity

theorem weight_le (q L : ℕ) (s : T ≤ S) : weight q L T ≤ weight q L S :=
  Finset.prod_le_prod' fun i _ =>
    Nat.pow_le_pow_left (Nat.add_le_add_right (remain_mono s i) _) _

lemma coordinate (v : y ≤ x) (d : x+1 ≤ 8*q*(L+1)*(x-y)) :
    2^(2*L) * (y+1)^pressure q L ≤ (x+1)^pressure q L := by
  have h := doubling (x := y+1) (Nat.succ_pos y)
    (show y+1 ≤ 8*q*(L+1)*(x-y) by omega)
  rw [show y+1+(x-y)=x+1 by omega] at h
  rw [pressure,pow_mul (y+1),pow_mul (x+1),← mul_pow]
  exact Nat.pow_le_pow_left h _

theorem weight_drop (a : T ≤ S) (v : j ∈ range (L+1))
    (d : remain S j + 1 ≤ 8*q*(L+1)*(remain S j - remain T j)) :
    2^(2*L) * weight q L T ≤ weight q L S := by
  unfold weight
  rw [← mul_prod_erase _ _ v,← mul_prod_erase _ (fun i => (remain S i+1)^pressure q L) v,
    ← mul_assoc]
  refine Nat.mul_le_mul (coordinate (remain_mono a j) d) ?_
  exact Finset.prod_le_prod' fun i _ =>
    Nat.pow_le_pow_left (Nat.add_le_add_right (remain_mono a i) _) _

#print axioms doubling
#print axioms weight_pos
#print axioms weight_le
#print axioms coordinate
#print axioms weight_drop
end Bounds667.Flags
