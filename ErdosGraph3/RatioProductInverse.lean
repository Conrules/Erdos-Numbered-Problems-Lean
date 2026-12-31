import ErdosGraph3.RatioProductThreshold

/-!
# An integer inverse for the product threshold

Rounding the square root upward gives exactly the strict inverse.
The rounding error will disappear in the normalized limits.
-/

noncomputable section
namespace Bounds627
open Finset SimpleGraph Real Filter RamseyGaps RamseyGaps.Inverse
open scoped Topology
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

def B (n : ℕ) := sInf {k : ℕ | p n ≤ k^2}

lemma upper_square (n : ℕ) : p n ≤ (B n)^2 := by
  exact Nat.sInf_mem (s := {k : ℕ | p n ≤ k^2})
    ⟨p n,Nat.le_self_pow (by decide) _⟩

lemma B_le : B n ≤ k ↔ p n ≤ k^2 := by
  constructor
  · exact fun h => (upper_square n).trans (Nat.pow_le_pow_left h 2)
  exact fun h => Nat.sInf_le (s := {k : ℕ | p n ≤ k^2}) h

lemma B_pos (h : 0 < n) : 0 < B n := by
  by_contra! r
  have t := B_le.mp r
  norm_num at t
  exact (p_pos h).ne' t

lemma lower_square (h : 0 < n) : (B n-1)^2 < p n :=
  lt_of_not_ge fun i => (Nat.sub_lt (B_pos h) (by decide : 0 < 1)).not_ge (B_le.mpr i)

theorem dual : Dual B P := fun k n _ => B_le.trans (product_threshold n k)

lemma B_grows : Tendsto B atTop atTop := dual.left

lemma P_grows : Tendsto P atTop atTop := dual.right

lemma p_grows : Tendsto p atTop atTop :=
  tendsto_atTop_mono (fun n => B_le.mpr (Nat.le_self_pow (by decide) _)) B_grows
#print axioms upper_square
#print axioms lower_square
#print axioms dual
#print axioms B_grows
#print axioms p_grows
end Bounds627
