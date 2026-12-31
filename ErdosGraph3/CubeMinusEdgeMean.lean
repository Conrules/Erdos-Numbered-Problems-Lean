import ErdosGraph3.CubeMinusEdgeBudget

/-!
# A lower bound on walks by averaging over directed edges

For any parameter t ≥ 0, apply the arithmetic-geometric
mean inequality to pq, t³/p and t³/q, where p and q are
the endpoint degrees of a directed edge. Summing cancels
the degree denominators, also allowing isolated vertices.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

variable [Fintype V]

open Real
variable {d t m C E L N R : ℝ}

lemma local_mean {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 ≤ t) :
    3*t^2 ≤ p*q + t^3/p + t^3/q := by
  let r := √(p*q)
  have h : r^2 = p*q := sq_sqrt (by positivity)
  have z : 0 ≤ r := sqrt_nonneg _
  have b : 2*r ≤ p+q := by nlinarith [sq_nonneg (p-q)]
  have i := mul_nonneg (sq_nonneg (r-t)) (mul_nonneg z (show 0 ≤ r+2*t by positivity))
  have l := mul_le_mul_of_nonneg_right b (pow_nonneg ht 3)
  have u : t^3/p*(p*q) = t^3*q := by rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']
  have v : t^3/q*(p*q) = t^3*p := by rw [mul_comm p,← mul_assoc,div_mul_cancel₀ _ hq.ne']
  apply le_of_mul_le_mul_right _ (mul_pos hp hq)
  rw [add_mul,add_mul,u,v,← h]
  linarith only [i,l]

lemma dpos (h : G.Adj x y) : 0 < (D G x:ℝ) := by
  exact_mod_cast (show 0 < D G x from card_pos.mpr ⟨y,mem_ns.mpr h⟩)

lemma inverse_sum (G : SimpleGraph V) (ht : 0 ≤ t) :
    ∑ x, ∑ _y ∈ ns G x, (t^3 / D G x) ≤ Fintype.card V*t^3 := by
  have e (x : V) : ∑ _y ∈ ns G x, (t^3 / D G x) ≤ t^3 := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
    change t^3 / (D G x:ℝ)*D G x ≤ _
    by_cases f : D G x = 0
    · simpa only [f,Nat.cast_zero,mul_zero] using pow_nonneg ht 3
    exact (div_mul_cancel₀ _ (by exact_mod_cast f : (D G x:ℝ) ≠ 0)).le
  have a := sum_le_sum (s := univ) fun x _ => e x
  rwa [sum_const,nsmul_eq_mul,card_univ] at a

theorem mean (G : SimpleGraph V) (ht : 0 ≤ t) :
    3*t^2*volume G ≤ (walks G:ℝ) + 2*Fintype.card V*t^3 := by
  have r := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := ns G x)
    fun _ hy => local_mean (dpos (mem_ns.mp hy)) (dpos (mem_ns.mp hy).symm) ht
  have q (x : V) : ∑ _y ∈ ns G x, (3*t^2) = (#(ns G x):ℝ)*(3*t^2) := by
    rw [sum_const,nsmul_eq_mul]
  simp only [sum_add_distrib,q,← Finset.sum_mul] at r
  rw [reverse_sum G (fun _ y => t^3 / D G y)] at r
  have e : ∑ x, (#(ns G x):ℝ) = volume G := by simp [volume,D]
  rw [e] at r
  have m : ∑ x, ∑ y ∈ ns G x, (D G x:ℝ)*D G y = walks G := by simp [walks]
  rw [m] at r
  linarith only [r,inverse_sum G ht]

#print axioms local_mean
#print axioms inverse_sum
#print axioms mean
end Bounds766.EdgeCube
