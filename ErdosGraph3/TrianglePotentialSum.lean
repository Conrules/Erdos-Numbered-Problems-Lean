import ErdosGraph3.TrianglePotentialLoss

/-!
# Summing the losses at a vertex

The number of lost edges at x, summed over the possible
centres, counts length-two walks starting at x that do not
immediately return. Apply the discrete tangent bound.
-/

noncomputable section
namespace Bounds544.Shearer
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T B : Finset V}
  {x y z : V} {k m n d a b : ℕ}

lemma loss_sum (h : Limited G S 2) (i : x ∈ S) :
    ∑ z ∈ near Gᶜ S x, ((deg G S x:ℝ) - deg G (near Gᶜ S z) x) =
      ∑ y ∈ near G S x, ((deg G S y:ℝ) - 1) := by
  have r := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun z y => ¬Gᶜ.Adj z y) (s := near Gᶜ S x) (t := near G S x)
  have w := congrArg Nat.cast (α := ℕ) (β := ℝ) r
  simp only [Nat.cast_sum,bipartiteAbove,bipartiteBelow] at w
  refine Eq.trans ?_ (w.trans ?_)
  · refine sum_congr rfl fun z _ => ?_
    have a := residual G S x z
    have u := congrArg Nat.cast (α := ℕ) (β := ℝ) a
    rw [Nat.cast_add] at u
    exact sub_eq_iff_eq_add'.mpr u.symm
  refine sum_congr rfl fun y j => ?_
  rw [lost_on_edge h i j]
  have a := card_erase_add_one (backward i j)
  exact eq_sub_iff_add_eq.mpr (by exact_mod_cast a)

lemma contribution (h : Limited G S 2) (i : x ∈ S) :
    (deg Gᶜ S x:ℝ) * f (deg G S x) +
    (∑ y ∈ near G S x, ((deg G S y:ℝ)-1)*slope (deg G S x)) ≤
    ∑ z ∈ near Gᶜ S x, f (deg G (near Gᶜ S z) x) := by
  rw [← sum_mul,← loss_sum h i,sum_mul]
  have t : (∑ _ ∈ near Gᶜ S x, f (deg G S x)) = (deg Gᶜ S x:ℝ) * f (deg G S x) := by
    rw [sum_const,nsmul_eq_mul]
  rw [← t,← sum_add_distrib]
  exact sum_le_sum fun z _ => tangent (Nat.le.intro (residual G S x z))

#print axioms loss_sum
#print axioms contribution
end Bounds544.Shearer
