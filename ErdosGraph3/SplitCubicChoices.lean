import ErdosGraph3.SplitCubicWalsh

/-!
# Marked and unmarked factors as exact sign coefficients

Each Boolean switch selects either a kernel value or one.
Its coefficient at a subset has a half-difference on that
subset and a half-sum at every other position.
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

def turn (t : ℝ) (b : Bool) := if b then t else 1

def part (D : Finset I) (i : I) (t : ℝ) :=
  if i ∈ D then (t-1)/2 else (t+1)/2

omit [Fintype I] in
theorem flip_sum (D : Finset I) (i : I) (t : ℝ) :
    ∑ b : Bool, 1/2 * bit D i b * turn t b = part D i t := by
  by_cases h : i ∈ D <;> simp [part,bit,turn,h] <;> ring

theorem response (D : Finset I) (t : I → ℝ) :
    ∑ s : I → Bool, uniform s * character D s * (∏ i, turn (t i) (s i)) =
      ∏ i, part D i (t i) := by
  simp only [uniform,character,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => 1/2 * bit D i b * turn (t i) b)]
  exact prod_congr rfl (fun i _ => flip_sum D i _)

def onOff (U : X → Y → ℝ) (V : I → X → Y → ℝ) (s : I → Bool) (i : X) (j : Y) :=
  U i j * ∏ l, turn (V l i j) (s l)

def marked (U : X → Y → ℝ) (V : I → X → Y → ℝ) (D : Finset I) (i : X) (j : Y) :=
  U i j * ∏ l, part D l (V l i j)

omit [Fintype X] [Fintype Y] in
theorem identify (μ : X → ℝ) (ν : Y → ℝ) (U : X → Y → ℝ)
    (V : I → X → Y → ℝ) (D : Finset I) :
    coeff uniform (character D) (fun s => op μ ν (onOff U V s)) = op μ ν (marked U V D) := by
  ext i j
  simp only [coeff,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,op,operator,
    of_apply,onOff,marked]
  rw [← response D (fun l => V l i j),Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro s _
  ring

#print axioms response
#print axioms identify
end Bounds562.Cubic
