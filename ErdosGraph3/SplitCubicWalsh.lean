import ErdosGraph3.SplitCubicCoefficients

/-!
# Orthogonal characters on independent Boolean choices

A positive choice uses the factor. A negative choice omits it.
The character at a set of addresses multiplies the signs only
on those addresses.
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

def uniform (_ : I → Bool) : ℝ := ∏ _i : I, 1/2

def bit (D : Finset I) (i : I) (b : Bool) : ℝ :=
  if i ∈ D then (if b then 1 else -1) else 1

def character (D : Finset I) (x : I → Bool) := ∏ i, bit D i (x i)

omit [DecidableEq I] in
theorem uniform_nn (x : I → Bool) : 0 ≤ uniform x :=
  prod_nonneg (fun _ _ => by norm_num)

theorem uniform_sum (I : Type) [Fintype I] [DecidableEq I] :
    ∑ s : I → Bool, uniform s = 1 := by
  rw [show (∑ s : I → Bool, uniform s) =
    ∏ _i : I, ∑ _b : Bool, (1:ℝ)/2 from (Fintype.prod_sum (fun (_ : I) (_ : Bool) =>
      (1:ℝ)/2)).symm]
  exact prod_eq_one fun i _ => by norm_num [Fintype.sum_bool]

omit [Fintype I] in
theorem bit_sum (D E : Finset I) (i : I) :
    (∑ b : Bool, 1/2 * bit D i b * bit E i b) = if (i ∈ D ↔ i ∈ E) then 1 else 0 := by
  by_cases h : i ∈ D <;> by_cases g : i ∈ E <;>
    norm_num [bit,h,g,Fintype.sum_bool]

theorem orthogonal (I : Type) [Fintype I] [DecidableEq I] :
    Ortho (@uniform I _) (@character I _ _) := by
  intro D E
  simp only [uniform,character,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => 1/2 * bit D i b * bit E i b)]
  by_cases h : D = E
  · subst E
    rw [if_pos rfl]
    exact prod_eq_one fun i _ => by rw [bit_sum,if_pos Iff.rfl]
  rw [if_neg h]
  have t : ∃ i, ¬(i ∈ D ↔ i ∈ E) := by
    by_contra! p
    exact h (Finset.ext p)
  obtain ⟨i,t⟩ := t
  exact prod_eq_zero (mem_univ i) (by rw [bit_sum,if_neg t])

#print axioms uniform_sum
#print axioms orthogonal
end Bounds562.Cubic
