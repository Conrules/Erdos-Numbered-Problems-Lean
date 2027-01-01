import ErdosGraph3.TrianglePotentialCompare

/-!
# Average cost of deleting a closed neighbourhood

Average over the choice of centre. The decrease of the sum
of Shearer weights is at most one in expectation.
-/

noncomputable section
namespace Bounds544.Shearer
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T B : Finset V}
  {x y z : V} {k m n d a b : ℕ}

lemma local_balance (G : SimpleGraph V) (i : x ∈ S) :
    #S * f (deg G S x) - 1 = (deg Gᶜ S x:ℝ)*f (deg G S x) +
      (deg G S x:ℝ)*(deg G S x-1:ℝ)*slope (deg G S x) := by
  have b := congrArg Nat.cast (α := ℕ) (β := ℝ) (deg_add G i)
  push_cast at b
  rw [← b]
  linarith only [balance (deg G S x)]

theorem average (g : Limited G S 2) :
    #S * (weight G S-1) ≤ ∑ z ∈ S, weight G (near Gᶜ S z) := by
  have h : (∑ x ∈ S, (#S * f (deg G S x) - 1)) = #S * (weight G S-1) := by
    rw [sum_sub_distrib,← mul_sum,weight,sum_const,nsmul_eq_mul,mul_sub]
  rw [← h,sum_congr rfl (fun x i => local_balance G i),sum_add_distrib]
  refine le_trans (add_le_add le_rfl (compare G S)) ?_
  rw [← sum_add_distrib]
  refine (sum_le_sum fun x i => contribution g i).trans ?_
  exact (flip Gᶜ S (fun x z => f (deg G (near Gᶜ S z) x))).le

#print axioms local_balance
#print axioms average
end Bounds544.Shearer
