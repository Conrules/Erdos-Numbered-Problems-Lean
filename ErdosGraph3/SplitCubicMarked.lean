import ErdosGraph3.SplitCubicIntegrated

/-!
# The two- and three-edge gains in a marked triangle

These inequalities supply the triangle step leading to (2.11)
of the proposed argument. The divisor is the number of available
marks. For the two-edge case the common row space is X.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {I : Type} [Fintype I] [DecidableEq I]
  {w : S → ℝ} {μ : S → X → ℝ} {ν : S → Y → ℝ} {τ : S → Z → ℝ}
  {D : Finset (Finset I)} {J : Finset I} {K : ℝ}

variable {A : Switch S X Y I} {B : Switch S Y Z I} {C : Switch S Z X I}
  {F : Switch S X Z I} {G : S → Y → Z → ℝ}

structure Bases (w : S → ℝ) (μ : S → X → ℝ) (ν : S → Y → ℝ) (τ : S → Z → ℝ) : Prop where
  outside : ∀ s, 0 ≤ w s
  x : ∀ s i, 0 ≤ μ s i
  y : ∀ s j, 0 ≤ ν s j
  z : ∀ s k, 0 ≤ τ s k

theorem three (p : Bases w μ ν τ)
    (ha : A.Bound w μ ν K) (hb : B.Bound w ν τ K) (hc : C.Bound w τ μ K)
    (ea : A.Flat w μ ν D J) (eb : B.Flat w ν τ D J) (ec : C.Flat w τ μ D J) :
    D.card * triangles w μ ν τ (A.mask J) (B.mask J) (C.mask J) ≤ K :=
  integrated p.outside p.x p.y p.z (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by ring) (Switch.saving p.outside ha ea) (Switch.saving p.outside hb eb)
    (Switch.saving p.outside hc ec)

theorem two (p : Bases w μ ν τ)
    (ha : A.Bound w μ ν K) (hf : F.Bound w μ τ K) (g : cm w ν τ G ≤ K)
    (ea : A.Fixed μ ν D J) (ef : F.Fixed μ τ D J) :
    D.card * triangles w μ ν τ (A.mask J) G (fun s => Function.swap (F.mask J s)) ≤ K := by
  have t := Switch.strong p.outside hf ef
  rw [← cm_swap] at t
  refine integrated p.outside p.x p.y p.z
    (pow_nonneg (Real.sqrt_nonneg _) 3) zero_le_one (pow_nonneg (Real.sqrt_nonneg _) 3)
    ?_ (Switch.strong p.outside ha ea) (by rwa [one_mul]) t
  rw [mul_one,← mul_pow,Real.mul_self_sqrt (Nat.cast_nonneg _)]

#print axioms three
#print axioms two
end Bounds562.Cubic
