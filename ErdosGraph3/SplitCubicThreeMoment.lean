import ErdosGraph3.SplitCubicThreeValue
import ErdosGraph3.SplitCubicTwoMoment

/-!
# The three-factor moment estimate

This is the three-factor counterpart to two_moment. As in
(2.11), the denominator is the number of ways of choosing
the common marked positions from an active list.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {μ : X → ℝ} {ν : Y → ℝ} {τ : Z → ℝ} {W : X → Y → ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]

variable {H : Type} [Fintype H]

variable {m r : ℕ} {K : ℝ}
  {β : H → ℝ} {A : H → X → ℝ} {B : H → Y → ℝ} {C : H → Z → ℝ}
  {P : X → Y → ℝ} {Q : Y → Z → ℝ} {R : Z → X → ℝ}
  {U : H → X → Y → ℝ} {V : H → Y → Z → ℝ} {F : H → Z → X → ℝ}

theorem three_moment
    (p : Bases (iid β) (side μ A) (side ν B) (side τ C) (S := Total m r 3 → H))
    (ha : (across (slot m r (0 : Fin 3)) P U).Bound (iid β) (side μ A) (side ν B) K)
    (hb : (across (slot m r (1 : Fin 3)) Q V).Bound (iid β) (side ν B) (side τ C) K)
    (hc : (across (slot m r (2 : Fin 3)) R F).Bound (iid β) (side τ C) (side μ A) K) :
    (m+r).choose m * |∑ x, ∑ y, ∑ z,
      μ x * ν y * τ z * P x y * Q y z * R z x * threeValue m r β A B C U V F x y z| ≤ K := by
  have e := three_iid (I := Idx m r) (L := Total m r 3)
    (g₁ := slot m r (0 : Fin 3)) (g₂ := slot m r (1 : Fin 3)) (g₃ := slot m r (2 : Fin 3))
    (β := β) (μ := μ) (ν := ν) (τ := τ) (A := A) (B := B) (C := C)
    (P := P) (Q := Q) (R := R) (U := U) (V := V) (F := F) (K := K) (common m r) p ha hb hc
  rw [common_size,idx_size] at e
  rw [three_cycle]
  apply le_trans _ e
  unfold triangles
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact absolute p.outside

#print axioms three_moment
end Bounds562.Cubic
