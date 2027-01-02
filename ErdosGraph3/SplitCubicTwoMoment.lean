import ErdosGraph3.SplitCubicTwoValue

/-!
# The two-factor moment estimate

The exponent m counts common indices and r counts private
indices per factor. The only analytic hypotheses are integrated
cubic trace bounds on the switch choices and the third edge.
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
  {w : S → ℝ} {β : S → H → ℝ} {b : S → Y → ℝ} {c : S → Z → ℝ}
  {U : S → H → Y → ℝ} {V : S → H → Z → ℝ} {G : S → Y → Z → ℝ}

theorem absolute {f : S → ℝ} (pw : ∀ s, 0 ≤ w s) :
    |∑ s, w s * f s| ≤ ∑ s, w s * |f s| := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun s _ => by rw [abs_mul,abs_of_nonneg (pw s)]

theorem two_moment (p : Bases w (fun s => iid (β s)) b c (X := Total m r 2 → H))
    (ha : (arm (slot m r (0 : Fin 2)) U).Bound w (fun s => iid (β s)) b K)
    (hf : (arm (slot m r (1 : Fin 2)) V).Bound w (fun s => iid (β s)) c K)
    (t : cm w b c G ≤ K) :
    (m+r).choose m * |∑ s, w s *
      ∑ y, ∑ z, b s y * c s z * G s y z * twoValue m r β U V s y z| ≤ K := by
  have e := two_iid (I := Idx m r) (L := Total m r 2) (g₁ := slot m r (0 : Fin 2))
    (g₂ := slot m r (1 : Fin 2)) (β := β) (w := w) (b := b) (c := c) (U := U) (V := V)
    (G := G) (K := K) (common m r) p ha hf t
  rw [common_size,idx_size] at e
  simp only [two_cycle]
  apply le_trans _ e
  unfold triangles
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact absolute p.outside

#print axioms two_moment
end Bounds562.Cubic
