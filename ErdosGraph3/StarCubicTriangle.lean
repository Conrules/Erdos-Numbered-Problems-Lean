import ErdosGraph3.StarCubicPetersen
import ErdosGraph3.StarThree
import ErdosGraph3.StarIntegral
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

/-!
# A triangle congruence at even degree

The third trace counts directed triangle walks. Reduction
modulo three and the Frobenius trace identity recover the
divisibility directly from the adjacency matrix.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix Two
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}


namespace EvenDegree

variable (h : Near G m 3)

include h

lemma triangle (odd : Odd m) :
    (3:ℤ) ∣ (Fintype.card V:ℤ)*(m+1) - 2*(#(heavy G 2):ℤ) := by
  have a : ((adj G)^3).trace = (Fintype.card V:ℤ)*(m+1) - 2*(#(heavy G 2):ℤ) := by
    apply Int.cast_injective (α := ℝ)
    rw [← cast_trace,map_pow,cast_adj,pow_succ',sq,eq_sub_of_add_eq h.sq,
      mul_sub,mul_add,Matrix.mul_smul,Matrix.mul_one,ones_right h.red,trace_sub,
      trace_add,trace_smul,trace_smul,trace_J,← first,h.three_first odd,M,trace_adjMatrix]
    simp only [smul_eq_mul]
    push_cast
    ring
  let f : ZMat V →+* Matrix V V (ZMod 3) := (Int.castRingHom _).mapMatrix
  have p (A : ZMat V) : (f A).trace = (A.trace : ZMod 3) := by
    simp only [Matrix.trace,diag_apply,Int.cast_sum]
    rfl
  have z : (adj G).trace = 0 := trace_adjMatrix ..
  have w := ZMod.trace_pow_card (p := 3) (f (adj G))
  rw [← map_pow,p,p,z,Int.cast_zero,zero_pow (by decide)] at w
  rw [← a]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp w

end EvenDegree
#print axioms EvenDegree.triangle
end Bounds552.Cubic
