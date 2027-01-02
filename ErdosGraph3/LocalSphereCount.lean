import ErdosGraph3.LocalSphereTail
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.IntervalCases

/-!
# Counting strict steps in Erdős 667

There are at least as many strict increases in the stated
range as positive divisors of p−1. We also record the next-to-last
jump for odd orders and examples at orders five, seven and thirteen.
-/

noncomputable section
namespace Bounds667.Sphere
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Growth (Floor increase)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u v w : V} {n N m k p q r t a b d i j h K : ℕ}

def steps (p : ℕ) :=
  (Finset.Ico 1 (endpoint p)).filter (fun q => c p q < c p (q+1))

theorem count (l : 4 ≤ p) : #(p-1).divisors ≤ #(steps p) := by
  apply card_le_card_of_injOn (before p)
  · intro t u
    obtain ⟨i,j,v⟩ := divisor l (Nat.mem_divisors.mp u).1
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨i,j⟩,v⟩
  intro t u y w e
  have a := (divisor l (Nat.mem_divisors.mp u).1).1
  have b := (divisor l (Nat.mem_divisors.mp w).1).1
  unfold before at a b e
  omega

theorem odd_lower (h : ℕ) :
    (h:ℝ)/(h+1) ≤ c (2*h+1) ((2*h).choose 2) := by
  apply unlock (t := 2) (r := 2*h) (by decide) le_rfl (by omega)
  rw [Nat.choose_succ_succ (2*h) 1,Nat.choose_one_right]

theorem odd_jump (l : 2 ≤ h) :
    c (2*h+1) ((2*h).choose 2 - 1) < c (2*h+1) ((2*h).choose 2) := by
  have r := divisor (p := 2*h+1) (t := 2) (by omega)
    (by rw [Nat.add_sub_cancel];exact dvd_mul_right _ _)
  have w := Nat.choose_pos (show 2 ≤ 2*h by omega)
  have f : before (2*h+1) 2 + 1 = (2*h).choose 2 := by
    rw [before,endpoint,Nat.add_sub_cancel]
    omega
  have t := r.2.2
  rwa [f,show before (2*h+1) 2 = (2*h).choose 2 - 1 by omega] at t

theorem five : StrictMonoOn (c 5) (Set.Icc 5 7) :=
  (factorial (p := 5) (m := 2) (by decide) (by decide)).2

theorem seven : StrictMonoOn (c 7) (Set.Icc 13 16) :=
  (factorial (p := 7) (m := 3) (by decide) (by decide)).2

theorem thirteen : StrictMonoOn (c 13) (Set.Icc 63 67) :=
  (tail (p := 13) (m := 4) (by decide) (by
    intro t a b
    interval_cases t <;> decide)).2

#print axioms count
#print axioms odd_lower
#print axioms odd_jump
#print axioms five
#print axioms seven
#print axioms thirteen
end Bounds667.Sphere
