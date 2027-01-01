import ErdosGraph3.BookDegreeLoss

/-!
# Accounting for lost neighbours

Sum over the centres that leave a given vertex in the graph.
Apply the left tangent estimate to all the surviving degrees.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open Bounds544.Shearer (deg backward deg_add residual total flip twice)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T P Q : Finset V}
  {x y z : V} {k m n d a b r t : ℕ}

lemma loss_sum (h : Book G S r) (i : x ∈ S) :
    (∑ y ∈ near G S x, excess r (deg G S y)) ≤
      ∑ z ∈ near Gᶜ S x, ((deg G S x:ℝ) - deg G (near Gᶜ S z) x) := by
  have a := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun z y => ¬Gᶜ.Adj z y) (s := near Gᶜ S x) (t := near G S x)
  have w := congrArg Nat.cast (α := ℕ) (β := ℝ) a
  simp only [Nat.cast_sum,bipartiteAbove,bipartiteBelow] at w
  refine (sum_le_sum fun y j => lost_on_edge h i j).trans (w.symm.trans ?_).le
  refine sum_congr rfl fun z _ => ?_
  have u := congrArg Nat.cast (α := ℕ) (β := ℝ) (residual G S x z)
  rw [Nat.cast_add] at u
  exact (sub_eq_iff_eq_add'.mpr u.symm).symm

theorem contribution (h : Book G S r) (i : x ∈ S) :
    (deg Gᶜ S x:ℝ) * f r (deg G S x) +
    (∑ y ∈ near G S x, excess r (deg G S y)*slope r (deg G S x)) ≤
    ∑ z ∈ near Gᶜ S x, f r (deg G (near Gᶜ S z) x) := by
  rw [← sum_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (loss_sum h i)
    (slope_nonneg r _))).trans ?_
  have t : (∑ _ ∈ near Gᶜ S x, f r (deg G S x)) = (deg Gᶜ S x:ℝ) * f r (deg G S x) := by
    rw [sum_const,nsmul_eq_mul]
  rw [sum_mul,← t,← sum_add_distrib]
  exact sum_le_sum fun z _ => lower r (Nat.le.intro (residual G S x z))
#print axioms loss_sum
#print axioms contribution
end Bounds159.Weight
