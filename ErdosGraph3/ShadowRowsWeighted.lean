import ErdosGraph3.ShadowRowsCounts

/-!
# The second moment of the approximating rows, weighted by degree

Use the quadratic score separately in each row class.
The square of the degree sum in that class is controlled
by its degree second moment. The additive loss is linear
in the number of distinct fitted rows.
-/

noncomputable section
namespace Bounds1178.Rows
open Finset SimpleGraph Bounds810 Bounds1178.Energy Filter
open scoped Classical

variable {V X : Type} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {L : V → X} {A : Finset V} {W U : V → V → ℝ} {f g : V → ℝ}
  {h κ k n : ℕ} {δ ε b : ℝ}

lemma col_total (G : SimpleGraph V) (A : Finset V) :
    ∑ y, col G A y = ∑ x ∈ A, deg G x := sum_comm

lemma mean_score (G : SimpleGraph V) (A : Finset V) (h κ : ℕ) :
    ∑ x ∈ A, score G h κ (mean G A) x =
      mass A * (∑ y, (mean G A y)^2) - rate h κ*(∑ x ∈ A, deg G x) := by
  rw [total_score,← col_total,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← mean_eq]
  ring

lemma weighted_bound {M : ℝ} (u : Energy.Uniform G h κ 0 M) (p : 0 ≤ M)
    (A : Finset V) :
    ∑ x ∈ A, deg G x * (∑ y, (mean G A y)^2) ≤
      rate h κ * (∑ x ∈ A, (deg G x)^2) + order V*M := by
  rcases A.eq_empty_or_nonempty with rfl|q
  · simpa using mul_nonneg (order_nn V) p
  have d : 0 < mass A := by exact_mod_cast card_pos.mpr q
  have a := u A (mean G A)
  rw [mean_score,zero_mul,zero_mul,zero_add] at a
  have f : 0 ≤ ∑ x ∈ A, deg G x := sum_nonneg fun x _ => deg_nn G x
  have t : ∑ x ∈ A, deg G x ≤ mass A*order V :=
    (sum_le_sum (s := A) fun x _ => deg_le G x).trans (by simp [mass])
  have b := mul_le_mul_of_nonneg_left (squares A (deg G))
    (show 0 ≤ rate h κ by unfold rate; positivity)
  rw [← sum_mul]
  apply (mul_le_mul_iff_right₀ d).mp
  unfold mass at *
  linarith only [b,mul_le_mul_of_nonneg_right a f,mul_le_mul_of_nonneg_right t p]

lemma weighted_rows [Fintype X] {M : ℝ} (u : Energy.Uniform G h κ 0 M) (p : 0 ≤ M)
    (L : V → X) :
    second G (rows G L) ≤ rate h κ * moment G + Fintype.card X * (order V*M) := by
  have t := sum_le_sum (s := univ) fun i _ => weighted_bound u p (cell L i)
  rw [sum_add_distrib,← mul_sum,← partition L (fun x => deg G x ^ 2),
    sum_const,nsmul_eq_mul,card_univ] at t
  rw [second,partition L]
  apply le_trans _ t
  refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun x m => ?_)
  simp only [rows,mem_cell.mp m]

#print axioms mean_score
#print axioms weighted_bound
#print axioms weighted_rows
end Bounds1178.Rows
