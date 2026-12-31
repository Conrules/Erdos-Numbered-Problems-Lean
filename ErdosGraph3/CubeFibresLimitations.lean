import ErdosGraph3.CubeFibresEnvelope
import ErdosGraph3.CubeFibresBandBest

/-!
# Erdős 576. Both coefficients are sharp in the specified family

The bound is uniform in the selected set and its order.
It applies to any regular base with the stated intersection
and coordinate-class conditions. The near-optimal construction
has a loss of order N, matching this estimate through N^(5/4).
This restriction to a family is essential to the argument.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {U W : Type*} [Fintype U] {R : U → U → Prop} {S : Finset U}
  {part : U → W} {q d : ℕ} {x y : U}

open Real

theorem integral_bound [Fintype W] [LinearOrder S] (p : 0 < q)
    (size : Fintype.card U = q^4) (classes : Fintype.card W = q^2) (h : Thin R)
    (reg : ∀ x, count R x = q^2) (sep : Separates R part)
    (sym : ∀ ⦃x y⦄, R x y → R y x) :
    q^3*(2*(liftGraph S sym).edgeSet.ncard)+(q+1)*#S^2 ≤
      q^3*(4*q^6+4*#S*q^2)+q^4*#S := by
  have b := mixing p size classes h reg sep S
  have a := lift_le (S := S) sym reg
  rw [size] at a
  linarith only [b,Nat.mul_le_mul_left (q^3) a,Nat.zero_le (q^3*loops R)]

theorem lift_envelope [Fintype W] [LinearOrder S] {n : ℕ} (p : 0 < q)
    (size : Fintype.card U = q^4) (classes : Fintype.card W = q^2) (h : Thin R)
    (reg : ∀ x, count R x = q^2) (sep : Separates R part)
    (sym : ∀ ⦃x y⦄, R x y → R y x) (sz : n = 2*q^4 + #S) :
    ((liftGraph S sym).edgeSet.ncard:ℝ) ≤ lead*n*√(n:ℝ) +
      nextTerm*n*√(√(n:ℝ)) + n/256 := by
  apply envelope (P := q) (s := #S) (by exact_mod_cast (show 1 ≤ q from p))
    (by positivity) (by exact_mod_cast sz)
  exact_mod_cast integral_bound p size classes h reg sep sym (S := S)

#print axioms integral_bound
#print axioms lift_envelope
end Bounds576
