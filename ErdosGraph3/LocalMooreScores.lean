import ErdosGraph3.LocalMooreHigh

/-!
# The restricted second moment at orders 13 and 14

Use u²+6 ≥ 5u at every vertex, with u counting neighbours
of degree four. At a vertex of degree four, the stronger
bound u ≤ n−13 yields an extra six or three units.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

def bonus (n : ℕ) := 45 - 3*n

def left (G : SimpleGraph V) (S : Finset V) (n : ℕ) (x : V) :=
  5 * deg G (high G S) x + (if x ∈ high G S then bonus n else 0)

def right (G : SimpleGraph V) (S : Finset V) (x : V) :=
  (deg G (high G S) x)^2 + 6 + (if x ∈ high G S then deg G (high G S) x else 0)

lemma Frame.point (f : Frame G S n) (x : V) : left G S n x ≤ right G S x := by
  rw [left,right]
  by_cases i : x ∈ high G S
  · rw [if_pos i,if_pos i,bonus]
    have a := f.neighbours i
    have b := f.upper
    have c : deg G (high G S) x ≤ 1 := by omega
    obtain e|e : deg G (high G S) x = 0 ∨ deg G (high G S) x = 1 := by omega
    · rw [e];omega
    rw [e] at a ⊢
    omega
  rw [if_neg i,if_neg i,add_zero,add_zero]
  exact integer 2 _

lemma left_sum (G : SimpleGraph V) (S : Finset V) (n : ℕ) :
    ∑ x ∈ S, left G S n x = 5*(#(high G S)*4) + #(high G S)*bonus n := by
  unfold left
  rw [sum_add_distrib,←mul_sum,swap,totals,mark_sum (high_sub _ _),sum_const,smul_eq_mul]

lemma Frame.right_sum (f : Frame G S n) :
    ∑ x ∈ S, right G S x ≤ #(high G S)*3 + #(high G S)*#(high G S) + n*6 := by
  unfold right
  rw [sum_add_distrib,sum_add_distrib,mark_sum (high_sub _ _),sum_const,smul_eq_mul,f.size]
  have v := f.second
  omega

theorem Frame.restriction (f : Frame G S n) :
    5*(#(high G S)*4) + #(high G S)*bonus n ≤
      #(high G S)*3 + #(high G S)*#(high G S) + n*6 := by
  rw [← left_sum]
  exact (sum_le_sum fun _ _ => f.point _).trans f.right_sum
#print axioms Frame.point
#print axioms left_sum
#print axioms Frame.right_sum
#print axioms Frame.restriction
end Bounds667.Moore
