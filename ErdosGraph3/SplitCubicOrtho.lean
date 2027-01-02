import ErdosGraph3.SplitCubicJensen

/-!
# Rectangular matrices with orthogonal scalar coefficients

An orthonormal family of functions on any finite probability
space may be used to extract coefficients. The family need
not span all the scalar functions.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {P Q : Matrix X X ℝ} {w : S → ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {f : I → S → ℝ}

def Ortho (w : S → ℝ) (f : I → S → ℝ) :=
  ∀ i j, (∑ s, w s * f i s * f j s) = if i = j then 1 else 0

def coeff (w g : S → ℝ) (A : S → Matrix Y X ℝ) :=
  ∑ s, (w s * g s) • A s

def combine (f : I → S → ℝ) (B : I → Matrix Y X ℝ) (s : S) :=
  ∑ i, f i s • B i

def cross (w : S → ℝ) (A B : S → Matrix Y X ℝ) :=
  ∑ s, w s • ((A s)ᵀ * B s)

omit [Fintype X] [Fintype Y] in
theorem extract (h : Ortho w f) (B : I → Matrix Y X ℝ) (i : I) :
    coeff w (f i) (combine f B) = B i := by
  simp only [coeff,combine,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul,h i]
  simp [ite_smul]

omit [Fintype X] [DecidableEq I] in
theorem cross_coeff (w : S → ℝ) (f : I → S → ℝ) (B : I → Matrix Y X ℝ)
    (A : S → Matrix Y X ℝ) :
    cross w (combine f B) A = ∑ i, (B i)ᵀ * coeff w (f i) A := by
  simp only [cross,combine,transpose_sum,transpose_smul,Matrix.sum_mul,Matrix.smul_mul,
    Finset.smul_sum,smul_smul,coeff,Matrix.mul_sum,Matrix.mul_smul]
  rw [sum_comm]

omit [Fintype X] in
theorem cross_swap (w : S → ℝ) (A B : S → Matrix Y X ℝ) :
    (cross w A B)ᵀ = cross w B A := by
  simp only [cross,transpose_sum,transpose_smul,transpose_mul,transpose_transpose]

#print axioms extract
#print axioms cross_coeff
#print axioms cross_swap
end Bounds562.Cubic
