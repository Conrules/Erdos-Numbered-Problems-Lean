import ErdosGraph3.SplitMomentCancel

/-!
# The joint difference in terms of proper subproducts

Expanding over all subfamilies makes the meaning of the signed
moment explicit. When the number of factors is positive the
same identity holds for errors from one.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {H : Type} [Fintype H] {m r q : ℕ}

variable {b : H → ℝ} {v : Fin q → H → ℝ} {a d K : ℝ}

def submass (b : H → ℝ) (v : Fin q → H → ℝ) (D : Finset (Fin q)) :=
  ∑ h, b h * ∏ i ∈ D, v i h

def parity (D : Finset (Fin q)) : ℝ := (-1)^Dᶜ.card

theorem expand_joint (b : H → ℝ) (v : Fin q → H → ℝ) :
    2^q * joint b v = ∑ D, submass b v D * parity D := by
  unfold joint submass
  simp only [Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [mul_left_comm, mul_div_cancel₀ _ (by positivity : (2:ℝ)^q ≠ 0)]
  simp only [sub_eq_add_neg,Fintype.prod_add (fun i => v i h) (fun _ => (-1:ℝ)),
    Finset.mul_sum,parity,prod_const,mul_assoc]

theorem parity_sum (h : 0 < q) : ∑ D : Finset (Fin q), parity D = 0 := by
  have t := Fintype.prod_add (fun _ : Fin q => (1:ℝ)) (fun _ => (-1:ℝ))
  simpa [parity,prod_const,h.ne'] using t.symm

theorem errors (b : H → ℝ) (v : Fin q → H → ℝ) (h : 0 < q) :
    2^q * joint b v = ∑ D, (submass b v D-1) * parity D := by
  simp only [expand_joint,sub_mul,one_mul,sum_sub_distrib,parity_sum h,sub_zero]

theorem spare_eq (b : H → ℝ) (v : Fin q → H → ℝ) (i : Fin q) :
    spare b (v i) = (submass b v {i} + submass b v ∅)/2 := by
  simp only [spare,submass,prod_singleton,prod_empty,← sum_add_distrib,Finset.sum_div]
  exact sum_congr rfl (fun h _ => by ring)

#print axioms expand_joint
#print axioms errors
#print axioms spare_eq
end Bounds562.Cubic
