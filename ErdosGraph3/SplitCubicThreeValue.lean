import ErdosGraph3.SplitCubicProfile

/-!
# The three-factor star moment before averaging

The density of the repeated variable includes all three
singleton arms. A separate scalar product supplies each of
the three marked edges.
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

def weight (β : H → ℝ) (A : H → X → ℝ) (B : H → Y → ℝ) (C : H → Z → ℝ)
    (x : X) (y : Y) (z : Z) (h : H) := β h * A h x * B h y * C h z

def threeValue (m r : ℕ) (β : H → ℝ) (A : H → X → ℝ) (B : H → Y → ℝ) (C : H → Z → ℝ)
    (U : H → X → Y → ℝ) (V : H → Y → Z → ℝ) (F : H → Z → X → ℝ) (x : X) (y : Y) (z : Z) :=
  value m r (weight β A B C x y z) ![(fun h => U h x y),(fun h => V h y z),(fun h => F h z x)]

def edge (m r : ℕ) (a : Fin 3) (P : X → Y → ℝ) (U : H → X → Y → ℝ) :=
  (across (slot m r a) P U).mask (common m r)

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem three_terms (x : X) (y : Y) (z : Z) :
    μ x * ν y * τ z * P x y * Q y z * R z x * threeValue m r β A B C U V F x y z =
      ∑ u, iid β u * (side μ A u x * side ν B u y * side τ C u z *
        edge m r 0 P U u x y * edge m r 1 Q V u y z * edge m r 2 R F u z x) := by
  rw [threeValue,← expansion,Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Fin.prod_univ_three]
  simp only [edge,Switch.mask,across,marked,strip,iid,side,weight,prod_mul_distrib,
    Matrix.cons_val_zero,Matrix.cons_val_one,
    show ![(fun h => U h x y),(fun h => V h y z),(fun h => F h z x)] (2:Fin 3) =
      (fun h => F h z x) from rfl]
  ring

theorem three_cycle :
    ∑ x, ∑ y, ∑ z,
      μ x * ν y * τ z * P x y * Q y z * R z x * threeValue m r β A B C U V F x y z =
    ∑ u, iid β u * cycle (side μ A u) (side ν B u) (side τ C u)
      (edge m r 0 P U u) (edge m r 1 Q V u) (edge m r 2 R F u) := by
  conv_rhs =>
    simp only [cycle,Finset.mul_sum]
    rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun z _ => three_terms x y z

#print axioms three_terms
#print axioms three_cycle
end Bounds562.Cubic
