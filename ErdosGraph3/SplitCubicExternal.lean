import ErdosGraph3.SplitCubicSubset

/-!
# Averaging switched factors over outside positions

All the row and column weights may depend on the same outside
tuple. Each Boolean choice has to satisfy only an integrated
cubic bound.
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

def cm (w : S → ℝ) (μ : S → X → ℝ) (ν : S → Y → ℝ) (A : S → X → Y → ℝ) :=
  ∑ s, w s * cubic (μ s) (ν s) (A s)

structure Switch (S X Y I : Type) where
  U : S → X → Y → ℝ
  V : S → I → X → Y → ℝ

namespace Switch

variable (A : Switch S X Y I)

def mask (d : Finset I) (s : S) := marked (A.U s) (A.V s) d
def useAt (x : I → Bool) (s : S) := onOff (A.U s) (A.V s) x

def Bound (w : S → ℝ) (μ : S → X → ℝ) (ν : S → Y → ℝ) (K : ℝ) :=
  ∀ x, cm w μ ν (A.useAt x) ≤ K

def Flat (w : S → ℝ) (μ : S → X → ℝ) (ν : S → Y → ℝ)
    (D : Finset (Finset I)) (J : Finset I) :=
  ∀ d ∈ D, cm w μ ν (A.mask J) ≤ cm w μ ν (A.mask d)

def Fixed (μ : S → X → ℝ) (ν : S → Y → ℝ) (D : Finset (Finset I)) (J : Finset I) :=
  ∀ s d, d ∈ D → col (μ s) (ν s) (A.mask d s) = col (μ s) (ν s) (A.mask J s)

theorem average_bound (h : A.Bound w μ ν K) :
    ∑ s, w s * cost (μ s) (ν s) (A.U s) (A.V s) ≤ K := by
  simp only [cost,Finset.mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ x, uniform x * cm w μ ν (A.useAt x) := by
      simp only [cm,Finset.mul_sum,useAt]
      exact sum_congr rfl fun x _ => sum_congr rfl fun s _ => mul_left_comm _ _ _
    _ ≤ ∑ x : I → Bool, uniform x * K :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (uniform_nn x)
    _ = K := by rw [← Finset.sum_mul,uniform_sum,one_mul]

end Switch

#print axioms Switch.average_bound
end Bounds562.Cubic
