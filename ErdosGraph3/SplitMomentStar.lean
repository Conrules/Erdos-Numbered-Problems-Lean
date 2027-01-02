import ErdosGraph3.SplitMomentCounts

/-!
# Both signed moment inequalities from duplication counts

The hypotheses use only nonnegative weighted counts and caps.
They suffice for the binomial moment bound with exponential
loss exp(3δ+θ). The two cutoffs on the required counts occur
in Net.Precise and Net.Coarse.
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

variable {m r : ℕ} {δ θ : ℝ}
  {w : S → ℝ} {β : S → H → ℝ} {b : S → Y → ℝ} {c : S → Z → ℝ}
  {U : S → H → Y → ℝ} {V : S → H → Z → ℝ} {G : S → Y → Z → ℝ}

theorem two_from_counts (d : 0 ≤ δ) (j : 0 < θ)
    (p : Bases w (fun s => iid (β s)) b c (X := Total m r 2 → H))
    (ha : (arm (slot m r (0 : Fin 2)) U).Counts w (fun s => iid (β s)) b δ θ)
    (hf : (arm (slot m r (1 : Fin 2)) V).Counts w (fun s => iid (β s)) c δ θ)
    (t : Counted w b c G δ θ) :
    (m+r).choose m * |∑ s, w s *
      ∑ y, ∑ z, b s y * c s z * G s y z * twoValue m r β U V s y z| ≤ exp (3*δ+θ) :=
  two_moment (m := m) (r := r) (β := β) (U := U) (V := V) (G := G)
    p (ha.bound p.outside d j) (hf.bound p.outside d j) (t.total p.outside d j)

section

variable
  {β : H → ℝ} {A : H → X → ℝ} {B : H → Y → ℝ} {C : H → Z → ℝ}
  {P : X → Y → ℝ} {Q : Y → Z → ℝ} {R : Z → X → ℝ}
  {U : H → X → Y → ℝ} {V : H → Y → Z → ℝ} {F : H → Z → X → ℝ}

theorem three_from_counts (d : 0 ≤ δ) (j : 0 < θ)
    (p : Bases (iid β) (side μ A) (side ν B) (side τ C) (S := Total m r 3 → H))
    (ha : (across (slot m r (0 : Fin 3)) P U).Counts (iid β) (side μ A) (side ν B) δ θ)
    (hb : (across (slot m r (1 : Fin 3)) Q V).Counts (iid β) (side ν B) (side τ C) δ θ)
    (hc : (across (slot m r (2 : Fin 3)) R F).Counts (iid β) (side τ C) (side μ A) δ θ) :
    (m+r).choose m * |∑ x, ∑ y, ∑ z,
      μ x * ν y * τ z * P x y * Q y z * R z x * threeValue m r β A B C U V F x y z| ≤
      exp (3*δ+θ) :=
  three_moment (m := m) (r := r) (β := β) (A := A) (B := B) (C := C) (P := P)
    (Q := Q) (R := R) (U := U) (V := V) (F := F) p
    (ha.bound p.outside d j) (hb.bound p.outside d j) (hc.bound p.outside d j)

end

#print axioms two_from_counts
#print axioms three_from_counts
end Bounds562.Cubic
