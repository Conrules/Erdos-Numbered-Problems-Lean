import ErdosGraph3.ShadowRowsCounts
import ErdosGraph3.ShadowRowsGap

/-!
# Testing the approximation on degree and triangle counts

Each replacement in the mixed count costs at most δn³.
There are just two replacements, since the coefficient
of the product remains the original adjacency matrix.
-/

noncomputable section
namespace Bounds1178.Rows
open Finset SimpleGraph Bounds810 Bounds1178.Energy Filter
open scoped Classical

variable {V X : Type} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {L : V → X} {A : Finset V} {W U : V → V → ℝ} {f g : V → ℝ}
  {h k n : ℕ} {δ ε b : ℝ}

lemma Close.first_bound (a : Close G W δ) :
    moment G ≤ first G W + δ*(order V)^3 := by
  have t (x : V) : (deg G x)^2 - deg G x * (∑ z, W x z) ≤
      order V * |gap G W (fun _ => 1) x| := by
    have b : gap G W (fun _ => 1) x = deg G x - ∑ z, W x z := by
      simp only [gap,mul_one,sum_sub_distrib,deg]
    rw [sq,← mul_sub,← b]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (deg_nn G x) |>.trans
      (mul_le_mul_of_nonneg_right (deg_le G x) (abs_nonneg _))
  have d := sum_le_sum (s := univ) fun x _ => t x
  rw [sum_sub_distrib,← mul_sum] at d
  have u := mul_le_mul_of_nonneg_left (a (fun _ => 1) (fun _ => by simp)) (order_nn V)
  unfold moment first
  linarith only [d,u]

lemma Close.single (a : Close G W δ) (q : UnitBox U) (y : V) :
    ∑ x, unitAt G.Adj x y * (∑ z, W x z * U y z) -
      ∑ x, unitAt G.Adj x y * (∑ z, unitAt G.Adj x z * U y z) ≤ δ*(order V)^2 := by
  have t := a (U y) (fun z => by rw [abs_of_nonneg (q y z).1]; exact (q y z).2)
  rw [← sum_sub_distrib]
  refine le_trans (sum_le_sum fun x _ => ?_) t
  have m : gap G W (U y) x =
      (∑ z, unitAt G.Adj x z * U y z) - ∑ z, W x z * U y z := by
    simp only [gap,sub_mul,sum_sub_distrib]
  rw [← mul_sub,← neg_sub,← m]
  exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (unit_nn G x y)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (unit_le G x y))

lemma Close.replace (a : Close G W δ) (q : UnitBox U) :
    mixed G W U ≤ mixed G (unitAt G.Adj) U + δ*(order V)^3 := by
  have t := sum_le_sum (s := univ) fun y _ => a.single q y
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ] at t
  have u (W : V → V → ℝ) : mixed G W U =
      ∑ y, ∑ x, unitAt G.Adj x y * ∑ z, W x z * U y z := sum_comm
  rw [u,u]
  unfold order
  linarith only [t]

theorem Close.tri (a : Close G W δ) (q : UnitBox W) :
    mixed G W W ≤ triangles G + 2*δ*(order V)^3 := by
  have u := a.replace q
  rw [mixed_comm G (unitAt G.Adj) W] at u
  unfold triangles
  linarith only [u,a.replace (adj_unit G)]

#print axioms Close.first_bound
#print axioms Close.replace
#print axioms Close.tri
end Bounds1178.Rows
