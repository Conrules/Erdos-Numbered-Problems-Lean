import ErdosGraph3.FourWeights

/-!
# Marginals after forgetting the last edge

For fixed poles x,y the two columns are independent. The column
distribution has uniform first margin. This cancels the correction
terms; the remaining quadratic form is nonnegative.
-/

namespace Bounds811.Four
open Finset
variable {V : Type*} [Fintype V]

def lift (B : C → Col → Col → ℤ) : Form :=
  fun a b c d e _ => B a (b,d) (c,e)

def diff (a : C) (p q : Col) : ℤ :=
  correction a p.1 p.2 q.1 + kernel a p q

namespace Weights
variable (W : Weights V)

def column (x y : V) (p : Col) : ℤ :=
  ∑ z, W.w x z p.1 * W.w y z p.2

theorem margin (x y : V) (i : C) :
    ∑ j, W.column x y (i,j) = 11*Fintype.card V := by
  unfold column
  rw [sum_comm]
  simp only [← mul_sum,W.unit,← sum_mul,W.regular]
  ring

theorem marginal (a : C) (p q : Col) :
    ∑ f, W.hist (a,p,q,f) =
      ∑ x, ∑ y, 11*W.w x y a*(W.column x y p*W.column x y q) := by
  unfold hist
  rw [sum_comm]
  have z : ∀ x y u v, ∑ f, W.weight (x,y,u,v) (a,p,q,f) =
      11*W.w x y a*((W.w x u p.1 * W.w y u p.2)*(W.w x v q.1 * W.w y v q.2)) := by
    intro x y u v
    simp only [weight,← mul_sum,W.unit]
    ring
  simp only [Fintype.sum_prod_type,z,column,sum_mul_sum]
  simp only [mul_sum]

theorem total_lift (B : C → Col → Col → ℤ) :
    W.total (lift B) =
      ∑ a, ∑ x, ∑ y, 11*W.w x y a*qform B a (W.column x y) := by
  unfold total
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  have b : ∀ p q : Col, ∑ f, W.hist (a,p,q,f) * read (lift B) (a,p,q,f) =
      ∑ x, ∑ y, 11*W.w x y a*(W.column x y p*W.column x y q*B a p q) := by
    intro p q
    change ∑ f, W.hist (a,p,q,f) * B a p q = _
    rw [← sum_mul,W.marginal]
    simp only [sum_mul,mul_assoc]
  have e : ∀ p, ∑ v : Col × C, W.hist (a,p,v) * read (lift B) (a,p,v) =
      ∑ q, ∑ x, ∑ y, 11*W.w x y a*(W.column x y p*W.column x y q*B a p q) := by
    intro p
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun q _ => b p q
  simp_rw [e]
  let t := fun s : Col × Col => fun u : V × V =>
    11*W.w u.1 u.2 a*(W.column u.1 u.2 s.1 * W.column u.1 u.2 s.2 * B a s.1 s.2)
  have z : (∑ s, ∑ u, t s u) = ∑ u, ∑ s, t s u := sum_comm
  simp only [Fintype.sum_prod_type,t] at z
  simp only [qform,mul_sum,Fintype.sum_prod_type]
  exact z

theorem delta_zero (x y : V) (i : C) :
    ∑ q, W.column x y q * delta i q.1 = 0 := by
  have e : ∀ j, delta i j = (if i = j then (11:ℤ) else 0)-1 := by
    intro j
    unfold delta
    split <;> decide
  rw [Fintype.sum_prod_type]
  simp only [← sum_mul,W.margin,e]
  rw [← mul_sum,sum_sub_distrib,sum_ite_eq,if_pos (mem_univ _)]
  simp [C]

theorem correction_zero (x y : V) (a b d : C) :
    ∑ q, W.column x y q * correction a b d q.1 = 0 := by
  unfold correction
  split_ifs <;> simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,mul_zero,sum_const_zero,
    mul_left_comm (W.column x y _) _ (delta _ _),← mul_sum,W.delta_zero] <;> ring

theorem diff_nonneg (x y : V) (a : C) : 0 ≤ qform diff a (W.column x y) := by
  have low := kernel_nonneg a (W.column x y)
  apply low.trans_eq
  refine sum_congr rfl fun p _ => ?_
  unfold diff
  simp only [mul_add,sum_add_distrib]
  have e : ∑ q, W.column x y p * W.column x y q * correction a p.1 p.2 q.1 = 0 := by
    simp only [mul_assoc,← mul_sum,W.correction_zero,mul_zero]
  rw [e,zero_add]

theorem total_diff : 0 ≤ W.total (lift diff) := by
  rw [W.total_lift]
  exact sum_nonneg fun a _ => sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (by decide) (W.nonneg x y a)) (W.diff_nonneg x y a)

#print axioms total_diff
end Weights
end Bounds811.Four
