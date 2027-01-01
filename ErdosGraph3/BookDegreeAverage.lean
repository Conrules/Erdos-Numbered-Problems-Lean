import ErdosGraph3.BookDegreeSum

/-!
# One unit of weight per deletion on average

Reverse the oriented edges and combine both orders with the
weight recurrence. The use of truncated subtraction avoids
negative contributions from low degrees.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open Bounds544.Shearer (deg backward deg_add residual total flip twice)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T P Q : Finset V}
  {x y z : V} {k m n d a b r t : ℕ}

theorem compare (r : ℕ) (G : SimpleGraph V) (S : Finset V) :
    (∑ x ∈ S, (deg G S x:ℝ)*excess r (deg G S x)*slope r (deg G S x)) ≤
    ∑ x ∈ S, ∑ y ∈ near G S x, excess r (deg G S y)*slope r (deg G S x) := by
  let F (x _ : V) := excess r (deg G S x)*slope r (deg G S x)
  let K (x y : V) := excess r (deg G S y)*slope r (deg G S x)
  have w : total G S F + total G S F ≤ total G S K + total G S K := by
    rw [← twice,← twice]
    refine sum_le_sum fun x i => sum_le_sum fun y j => ?_
    exact exchange r (card_pos.mpr ⟨y,j⟩) (card_pos.mpr ⟨x,backward i j⟩)
  have l : total G S F ≤ total G S K := by linarith only [w]
  refine le_trans ?_ l
  exact le_of_eq (sum_congr rfl fun x _ => by rw [sum_const,nsmul_eq_mul,mul_assoc])

lemma local_balance (r : ℕ) (G : SimpleGraph V) (i : x ∈ S) :
    #S * f r (deg G S x) - 1 = (deg Gᶜ S x:ℝ)*f r (deg G S x) +
      (deg G S x:ℝ)*excess r (deg G S x)*slope r (deg G S x) := by
  have b := congrArg Nat.cast (α := ℕ) (β := ℝ) (deg_add G i)
  push_cast at b
  rw [← b]
  linarith only [balance r (deg G S x)]

theorem average (g : Book G S r) :
    #S * (weight r G S-1) ≤ ∑ z ∈ S, weight r G (near Gᶜ S z) := by
  have h : (∑ x ∈ S, (#S * f r (deg G S x) - 1)) = #S * (weight r G S-1) := by
    rw [sum_sub_distrib,← mul_sum,weight,sum_const,nsmul_eq_mul,mul_sub]
  rw [← h,sum_congr rfl (fun x i => local_balance r G i),sum_add_distrib]
  refine le_trans (add_le_add le_rfl (compare r G S)) ?_
  rw [← sum_add_distrib]
  refine (sum_le_sum fun x i => contribution g i).trans ?_
  exact (flip Gᶜ S (fun x z => f r (deg G (near Gᶜ S z) x))).le
#print axioms compare
#print axioms local_balance
#print axioms average
end Bounds159.Weight
