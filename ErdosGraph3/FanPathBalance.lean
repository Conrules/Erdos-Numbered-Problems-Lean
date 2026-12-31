import ErdosGraph3.FanPathConstants

/-!
# Optimizing the trimming threshold

Choose t at distance at most one below 24 plus one third of
the fourth root of the order. This turns both types of error
into an explicit remainder of order n to the power 5/4.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y z u v w a b c d i j : V} {t q : ℕ} {S R : Finset V}

open Real
variable {n m r p : ℕ} {A B C e : ℝ}

lemma restore {u y N : ℝ} (hu : 12 ≤ u) (hy : 0 ≤ y) (hn : 0 ≤ N)
    (l : y ≤ 3*u) (r : u ≤ y/3+12) (c : C ≤ 23/36)
    (cost : u*A ≤ (u+12)*B) (b : B ≤ C*N*y^2 + 54*((u+12)*N)) :
    A ≤ C*N*y^2 + 41*N*y + 2592*N := by
  have hu' : 0 < u := by linarith
  have v := cost.trans (mul_le_mul_of_nonneg_left b (show 0 ≤ u+12 by linarith))
  have f : 12*C*y ≤ 23*u := by
    linarith only [mul_le_mul_of_nonneg_right c hy,l]
  have g : 54*(u+12)^2 ≤ 18*u*y+2592*u := by
    linarith only [mul_le_mul_of_nonneg_left r hu'.le,hu]
  apply le_of_mul_le_mul_left _ hu'
  linarith only [v,mul_le_mul_of_nonneg_right f (mul_nonneg hn hy),
    mul_le_mul_of_nonneg_right g hn]

def level (n : ℕ) : ℕ := ⌊√(√(n:ℝ))/3⌋₊ + 24

def error (n : ℕ) : ℝ := 41*n*√(√(n:ℝ)) + 2592*n

lemma level_large (n : ℕ) : 8 ≤ level n := by unfold level; omega

lemma untrim (no : ¬fan ⊑ G) (c : C ≤ 23/36)
    (b : ((trim G (level (Fintype.card V))).edgeSet.ncard:ℝ) ≤
      C*Fintype.card V*√(Fintype.card V) + 54*((level (Fintype.card V):ℝ)*Fintype.card V)) :
    (G.edgeSet.ncard:ℝ) ≤ C*Fintype.card V*√(Fintype.card V) + error (Fintype.card V) := by
  let n := Fintype.card V
  let t := level n
  let u : ℝ := ⌊√(√(n:ℝ))/3⌋₊ + (12:ℝ)
  have hu : 12 ≤ u := le_add_of_nonneg_left (by positivity)
  have lo : √(√(n:ℝ)) ≤ 3*u := by
    unfold u
    linarith only [Nat.lt_floor_add_one (√(√(n:ℝ))/3)]
  have hi : u ≤ √(√(n:ℝ))/3+12 := add_le_add_left (Nat.floor_le (by positivity)) _
  have e : (t:ℝ) = u+12 := by
    unfold t u level
    push_cast
    ring
  have h : (t:ℝ)*G.edgeSet.ncard ≤
      t*(↑(trim G t).edgeSet.ncard:ℝ) + 12*G.edgeSet.ncard := by
    exact_mod_cast trim_size no (level_large n)
  rw [e] at h
  have i : u*G.edgeSet.ncard ≤ (u+12)*(↑(trim G t).edgeSet.ncard:ℝ) := by
    linarith only [h]
  have z := restore hu (by positivity) (Nat.cast_nonneg (α := ℝ) n) lo hi c i
  rw [sq_sqrt (sqrt_nonneg _),← e] at z
  exact (z b).trans_eq (add_assoc ..)

#print axioms restore
#print axioms level_large
#print axioms untrim
end Bounds766.Fan
