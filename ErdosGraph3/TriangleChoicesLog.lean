import ErdosGraph3.TriangleChoicesThinning

/-!
# A logarithmic gain in the thinning bound

For fixed d, with b close to the binary logarithm of the
number of vertices, the multiplicative loss is at most a
constant depending on d times b / log b.
-/

noncomputable section
namespace Bounds667.Choices
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds159.Weight (Book)

open Bounds159.Weight (shifted excess_eq)
variable [Fintype V]

theorem thinning_log (h : Book G univ (d+1)) (p : 1 ≤ d) (a : 1 ≤ b)
    (l : Fintype.card V < 2^b) (g : Limited Gᶜ univ k) :
    ∃ (J : SimpleGraph V) (m : ℕ), J ≤ G ∧ Square.NoTri J ∧ Limited Jᶜ univ m ∧
      m * log ((bound d b+2:ℝ)/(d+3)) ≤ k * ((bound d b:ℝ)-d-1) := by
  obtain ⟨J,m,i,j,t,w⟩ := thinning h p a l g
  have v : d+1 ≤ bound d b := by
    have u : 1 ≤ 2^d := Nat.succ_le_of_lt (by positivity)
    have s := Nat.mul_le_mul_left (d*3) u
    have c := Nat.mul_le_mul_left (2*factor d) a
    unfold bound factor at *
    omega
  refine ⟨J,m,i,j,t,?_⟩
  have r := mul_le_mul_of_nonneg_left (shifted v) (Nat.cast_nonneg (α := ℝ) m)
  have q := mul_le_mul_of_nonneg_right w (Bounds159.Weight.excess_nonneg (d+1) (bound d b))
  rw [excess_eq v] at r q
  push_cast at r q
  rw [show (d:ℝ)+1+2 = d+3 by ring] at r
  linarith only [r,q]
#print axioms thinning_log
end Bounds667.Choices
