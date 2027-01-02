import ErdosGraph3.SplitMomentSeparated

/-!
# Ordinary mass conditions in place of cubic tests

A check on a switched kernel now consists of caps and
nonnegative counts along bounded duplication paths. It does
not require any prior estimate on singular values.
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
  {D : Finset (Finset I)} {J : Finset I} {K δ θ : ℝ}

variable {G : S → X → Y → ℝ} {A : Switch S X Y I}

def dataNet (μ : S → X → ℝ) (ν : S → Y → ℝ) (G : S → X → Y → ℝ)
    (a : ∀ s i, 0 ≤ μ s i) (b : ∀ s j, 0 ≤ ν s j) (p : ∀ s i j, 0 ≤ G s i j) :
    Net S where
  X := X
  Y := Y
  μ := μ
  ν := ν
  W := G
  left := a
  right := b
  pos := p

def Counted (w : S → ℝ) (μ : S → X → ℝ) (ν : S → Y → ℝ)
    (G : S → X → Y → ℝ) (δ θ : ℝ) :=
  ∃ (L D : ℝ) (a : ∀ s i, 0 ≤ μ s i) (b : ∀ s j, 0 ≤ ν s j)
      (p : ∀ s i j, 0 ≤ G s i j),
    let N := dataNet μ ν G a b p
    (∑ s, w s) ≤ exp L ∧ N.Cap L ∧ N.Precise w D δ θ ∧ N.Coarse w L D δ θ

def Switch.Counts (A : Switch S X Y I) (w : S → ℝ) (μ : S → X → ℝ)
    (ν : S → Y → ℝ) (δ θ : ℝ) :=
  ∀ x, Counted w μ ν (A.useAt x) δ θ

theorem Counted.total (h : Counted w μ ν G δ θ)
    (u : ∀ s, 0 ≤ w s) (d : 0 ≤ δ) (t : 0 < θ) : cm w μ ν G ≤ exp (3*δ+θ) := by
  obtain ⟨L,D,a,b,p,v,r,f,g⟩ := h
  exact Net.estimate u v r t d f g

omit [DecidableEq I] in
theorem Switch.Counts.bound (h : A.Counts w μ ν δ θ) (u : ∀ s, 0 ≤ w s)
    (d : 0 ≤ δ) (t : 0 < θ) : A.Bound w μ ν (exp (3*δ+θ)) :=
  fun x => (h x).total u d t

#print axioms Counted.total
#print axioms Switch.Counts.bound
end Bounds562.Cubic
