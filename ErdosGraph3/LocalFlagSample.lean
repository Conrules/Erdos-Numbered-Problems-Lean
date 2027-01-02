import ErdosGraph3.LocalFlagSubsequence
import ErdosGraph3.LocalFlagBinomial

/-!
# A sample with no prescribed-length compatible subsequence

The union bound ranges over sets of positions. Their order
is fixed, so the number of position choices is binomial.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

namespace Board
variable {X : Type} [Fintype X] {q N L h j k m n u : ℕ} {A T U : Finset X} {x y z : X}

variable (B : Board X q N)

theorem bound (w : N ≤ 2^L) (v : 0 < Fintype.card B.Flag) (l : length q L ≤ m)
    (n : ℕ) :
    #(((univ : Finset (Fin n)).powersetCard m).biUnion B.bad) ≤
      n.choose m * (2*choices N L)^m * Fintype.card B.Flag^(n-m) := by
  have h := sum_le_sum (s := (univ : Finset (Fin n)).powersetCard m)
    fun T i => B.bad_card (mem_powersetCard.mp i).2
  rw [sum_const,smul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin,← mul_assoc] at h
  exact card_biUnion_le.trans (h.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (B.total w v _ l))))

theorem sample (w : N ≤ 2^L) (v : 0 < Fintype.card B.Flag) (l : length q L ≤ m)
    (j : 0 < m) (h : 3*n*(2*choices N L) < m*Fintype.card B.Flag) :
    ∃ c : Fin n → B.Flag, ∀ T : Finset (Fin n), #T = m → ¬ B.compatible c T := by
  by_cases e : n < m
  · obtain ⟨f⟩ := Fintype.card_pos_iff.mp v
    refine ⟨fun _ => f, fun T a => ?_⟩
    have z := card_le_univ T
    rw [Fintype.card_fin] at z
    omega
  let D := ((univ : Finset (Fin n)).powersetCard m).biUnion B.bad
  have u : #D < #(univ : Finset (Fin n → B.Flag)) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    refine (B.bound w v l n).trans_lt ?_
    have a := Nat.mul_lt_mul_of_pos_right (small j h)
      (show 0 < Fintype.card B.Flag^(n-m) by positivity)
    rwa [← pow_add,Nat.add_sub_of_le (le_of_not_gt e)] at a
  obtain ⟨c,_,r⟩ := exists_mem_notMem_of_card_lt_card u
  exact ⟨c, fun T b a => r (mem_biUnion.mpr
    ⟨T,mem_powersetCard.mpr ⟨subset_univ _,b⟩,B.bad_mem.mpr a⟩)⟩

end Board

#print axioms Board.bound
#print axioms Board.sample
end Bounds667.Flags
