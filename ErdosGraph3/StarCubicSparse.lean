import ErdosGraph3.StarCubicHeavy

/-!
# An improved quadratic bound at even degree

Removing the internal contribution saves four more
units in the second factor. This is the counting
inequality of Alcántara, section 4, equation (5).
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}


namespace EvenDegree

variable (h : Near G m 3)

include h

theorem sparse (odd : Odd m) (l : 6 ≤ m) :
    ((m:ℝ)-1)^2 * #(heavy G 2) ≤
      ((Fintype.card V:ℝ) - #(heavy G 2))*(#(heavy G 2)+(m:ℝ)-6) := by
  let S := heavy G 2
  rcases S.eq_empty_or_nonempty with e|ne
  · have z : heavy G 2 = ∅ := e
    rw [z,card_empty,Nat.cast_zero,mul_zero,zero_add,sub_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast l))
  have p : 0 < (#S:ℝ) := by exact_mod_cast card_pos.mpr ne
  have a : ∑ x ∈ S, hit G S x = (#S:ℝ)*2 := by
    rw [sum_congr rfl (fun x i => (internal h odd i).1),sum_const,nsmul_eq_mul]
  have b : ∑ x ∈ S, hit G S x ^ 2 = (#S:ℝ)*2^2 := by
    rw [sum_congr rfl (fun x i => congrArg (fun a : ℝ => a^2) (internal h odd i).1),
      sum_const,nsmul_eq_mul]
  have c : (#S:ℝ)*2 ≤ inside (gap G) S := by
    have r := sum_le_sum (s := S) (fun x i => (internal h odd i).2)
    rw [sum_const,nsmul_eq_mul] at r
    exact r
  have u := sum_compl_add_sum S (hit G S)
  rw [a,h.hits] at u
  have w := sum_compl_add_sum S (fun x => hit G S x ^ 2)
  rw [b] at w
  have y : (∑ x ∈ Sᶜ, hit G S x ^ 2) ≤ (#S:ℝ)*(#S+(m:ℝ)-6) := by
    linarith only [w,c,moment h S]
  have e : ∑ x ∈ Sᶜ, hit G S x = ((m:ℝ)-1)*(#S:ℝ) := by linarith only [u]
  have r := (sq_sum_le_card_mul_sum_sq (s := Sᶜ) (f := hit G S)).trans
    (mul_le_mul_of_nonneg_left y (by positivity))
  rw [e,Finset.card_compl,Nat.cast_sub S.card_le_univ] at r
  apply le_of_mul_le_mul_right _ p
  change ((m:ℝ)-1)^2 * #S * #S ≤ ((Fintype.card V:ℝ)-#S)*(#S+(m:ℝ)-6)*#S
  linarith only [r]

end EvenDegree
#print axioms EvenDegree.sparse
end Bounds552.Cubic
