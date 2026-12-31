import ErdosGraph3.SkewScheduleForce
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.LinearCombination

/-!
# Consecutive binomial weights

Locate a largest atom of the binomial law using an identity
that also applies at the endpoints of the summation.
-/

noncomputable section
namespace Bounds563.Entropy
open Finset Real Filter Bounds563 Bounds563.Select
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

def weight (t : ℕ) (p : ℝ) (j : ℕ) :=
  p^j * (1-p)^(t-j) * (t.choose j:ℝ)

def mode (t : ℕ) (p : ℝ) := ⌊((t:ℝ)+1)*p⌋₊

def rate (p : ℝ) := log 2 - binEntropy p

lemma total (t : ℕ) (p : ℝ) : ∑ j ∈ range (t+1), weight t p j = 1 := by
  unfold weight
  rw [←add_pow,add_sub_cancel,one_pow]

lemma adjacent (h : j < t) (p : ℝ) :
    (weight t p (j+1)-weight t p j) * ((j:ℝ)+1) * (1-p) =
      weight t p j * (((t:ℝ)+1)*p-(j+1)) := by
  have e : (t.choose (j+1):ℝ) * (j+1) = (t.choose j:ℝ) * (t-j) :=
    by
      have f := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq t j)
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub h.le] using f
  have q : (1-p)^(t-(j+1)) * (1-p) = (1-p)^(t-j) := by
    rw [←pow_succ,show t-(j+1)+1 = t-j by omega]
  unfold weight
  rw [pow_succ p]
  linear_combination p^j * p * (1-p)^(t-(j+1)) * (1-p) * e
    + p^j * p * (t.choose j:ℝ) * (t-j) * q
#print axioms total
#print axioms adjacent
end Bounds563.Entropy
