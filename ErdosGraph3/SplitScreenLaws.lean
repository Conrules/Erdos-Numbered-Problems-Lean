import ErdosGraph3.StarCopiesExtension

/-!
# The two marginal errors in a pair comparison

We study the transfer of pair responses in Proposition 11.2
of Hexagon 2612.02598v2. All spaces are finite, with explicit
row and column normalization. The input discrepancy is the L1
distance of the joint atom masses, without a factor of 1/2.
-/

noncomputable section
namespace Bounds562.Star.Screen
open Finset Real Split
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ ρ ξ ζ : Law X} {ν τ : Law Y} {F G : X → Y → ℝ}
  {a b c r R L H M δ η ε e : ℝ}

structure Pair (μ : Law X) (ν : Law Y) (F : X → Y → ℝ) : Prop where
  pos : ∀ x y, 0 ≤ F x y
  row : ∀ x, mean ν (F x) = 1
  col : ∀ y, mean μ (fun x => F x y) = 1

def law (μ : Law X) (ν : Law Y) (F : X → Y → ℝ) (x : X) (y : Y) := μ x*(ν y*F x y)

def gap (μ : Law X) (ν : Law Y) (F : X → Y → ℝ)
    (ρ : Law X) (τ : Law Y) (G : X → Y → ℝ) :=
  ∑ x, ∑ y, |law μ ν F x y - law ρ τ G x y|

def dist (μ ρ : Law X) := ∑ x, |μ x - ρ x|

lemma Pair.first (p : Pair μ ν F) (x : X) : ∑ y, law μ ν F x y = μ x := by
  rw [show (∑ y, law μ ν F x y) = μ x * mean ν (F x) by
    simp only [law,mean,Finset.mul_sum],p.row,mul_one]

lemma Pair.second (p : Pair μ ν F) (y : Y) : ∑ x, law μ ν F x y = ν y := by
  rw [show (∑ x, law μ ν F x y) = ν y * mean μ (fun x => F x y) by
    simp only [law,mean,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _,p.col,mul_one]

theorem Pair.left (p : Pair μ ν F) (q : Pair ρ τ G) :
    dist μ ρ ≤ gap μ ν F ρ τ G := by
  apply sum_le_sum
  intro x _
  conv_lhs => rw [←p.first x,←q.first x,←sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

theorem Pair.right (p : Pair μ ν F) (q : Pair ρ τ G) :
    dist ν τ ≤ gap μ ν F ρ τ G := by
  rw [gap,sum_comm]
  apply sum_le_sum
  intro y _
  conv_lhs => rw [←p.second y,←q.second y,←sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

#print axioms Pair.left
#print axioms Pair.right
end Bounds562.Star.Screen
