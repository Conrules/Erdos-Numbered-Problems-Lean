import ErdosGraph3.CubeShapeProfile

/-!
# The ordinary density differs only on the diagonal

Convert with-replacement estimates for a rule into bounds
on complete squares of its graph. The diagonal contributes
precisely the average degree, between zero and n.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Shape

variable {m n d : ℕ} {f : Rules (Fin m)} {g : Rules (Fin n)}
  {i j : Fin n} {p q : ℝ}

open Bounds86.Dense

variable {H : Graph n} {η : ℝ}

theorem mass_nn (g : Rules (Fin n)) : 0 ≤ mass g := by
  unfold mass present
  exact sum_nonneg fun _ _ => (uniform _).nnE fun _ => ind_nn _

theorem area_eq (b : Blind univ g) :
    area g = 8 * pairs (sqRate g) univ + mass g := by
  rw [area,mass,presence,square_sum b]

theorem threshold (hn : 0 < n) (h : H ≤ cube n) :
    p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) ↔ p*n ≤ mass (edgeRule H) := by
  rw [edge_shift hn h,mass,presence]
  constructor <;> intro z <;> linarith only [z]

theorem ordinary (H : Graph n) :
    p*squareCount (cube n) ≤ (squareCount H : ℝ) ↔
      p*n*((n:ℝ)-1) ≤ 8*pairs (sqRate (edgeRule H)) univ := by
  rw [← from_rate H,← square_identity,mul_left_comm (8:ℝ),
    mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^n)]

theorem ordinary_upper (H : Graph n) :
    (squareCount H : ℝ) ≤ p*squareCount (cube n) ↔
      8*pairs (sqRate (edgeRule H)) univ ≤ p*n*((n:ℝ)-1) := by
  have w := congrArg (fun y => p*y) (all_squares n)
  conv_rhs => rw [← mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^n)]
  constructor <;> intro a <;> linarith only [a,w,square_identity H]

theorem lower (hn : 0 < n) (hp : p ≤ 1) (h : H ≤ cube n)
    (e : p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) (z : 1 ≤ η*((n:ℝ)-1)) :
    (profile p-η)*squareCount (cube n) ≤ (squareCount H : ℝ) := by
  have t := test hn (edge_blind H) ((threshold hn h).mp e)
  rw [area_eq (edge_blind H)] at t
  apply (ordinary H).mpr
  linarith only [t,max_mass (edgeRule H),
    mul_nonneg (profile_nn hp) (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α := ℝ) n)]

theorem upper (hn : 0 < n) (b : Blind univ g) (u : p*n ≤ mass g)
    (w : area g ≤ q*n^2 + 2*m*n) (v : q + 2*m ≤ η*((n:ℝ)-1)) :
    ∃ K : Graph n, K ≤ cube n ∧ p*n*2^(n-1) ≤ (K.edgeSet.ncard : ℝ) ∧
      (squareCount K : ℝ) ≤ (q+η)*squareCount (cube n) := by
  refine ⟨realize b,realize_sub _,?_,?_⟩
  · rw [threshold hn (realize_sub _),realize_rule]
    exact u
  rw [ordinary_upper,realize_rule]
  rw [area_eq b] at w
  linarith only [w,mass_nn g,mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α := ℝ) n)]

end Shape

#print axioms Shape.area_eq
#print axioms Shape.threshold
#print axioms Shape.ordinary
#print axioms Shape.ordinary_upper
#print axioms Shape.lower
#print axioms Shape.upper
end Bounds86
