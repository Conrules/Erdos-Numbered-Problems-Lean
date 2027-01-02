import ErdosGraph3.LocalFlagBoard

/-!
# Deleting a closed neighbourhood

Twice the number of removed edges is at least the minimum
degree times the number of removed vertices.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

lemma piece (t : T ⊆ S) (h : ∀ x ∈ S, r ≤ deg G S x) :
    2 * #(edges G T) + (#S - #T)*r ≤ 2 * #(edges G S) := by
  have a : ∑ x ∈ T, deg G T x ≤ ∑ x ∈ T, deg G S x := by
    refine sum_le_sum fun x _ => card_le_card ?_
    exact fun y i => mem_near.mpr ⟨t (mem_near.mp i).1,(mem_near.mp i).2⟩
  have b : ∑ _x ∈ S \ T, r ≤ ∑ x ∈ S \ T, deg G S x :=
    sum_le_sum fun _ i => h _ (mem_sdiff.mp i).1
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset t] at b
  rw [← handshake,← handshake]
  refine (Nat.add_le_add a b).trans_eq ?_
  rw [add_comm,sum_sdiff t]

lemma triangle (a r : ℕ) : 2*a*(r+1) ≤ r*(r+1) + a*(a+1) := by
  have w : (0:ℤ) ≤ ((r:ℤ) - a) * ((r:ℤ) - a + 1) := by
    rcases le_or_gt (a:ℤ) r with h|h
    · exact mul_nonneg (by omega) (by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  zify
  linarith only [w]

#print axioms piece
#print axioms triangle
end Bounds667.Flags
