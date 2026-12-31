import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Moments of sign rows for Erdős 560

Use the binary encoding of an incidence matrix. A sum of
weighted inner products is a sum of squares over the
column coordinates. No independence assumption is made.
-/

noncomputable section
namespace Bounds560.Code
open Finset Real
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y : Finset W} {v : V → W → ℝ}
  {x y : V} {i j : W} {a b c d t u r p q z : ℝ}

def Signs (v : V → W → ℝ) := ∀ x i, v x i ^ 2 = 1

def dot (Y : Finset W) (v : V → W → ℝ) (x y : V) :=
  ∑ i ∈ Y, v x i * v y i

lemma self (s : Signs v) (Y : Finset W) (x : V) :
    dot Y v x x = #Y := by
  simp only [dot,←sq,s _,sum_const,nsmul_eq_mul,mul_one]

lemma squares (X : Finset V) (f : V → ℝ) :
    (∑ x ∈ X, ∑ y ∈ X, f x * f y) = (∑ x ∈ X, f x)^2 := by
  rw [sq,sum_mul]
  simp_rw [mul_sum]

lemma columns (X : Finset V) (Y : Finset W) (v : V → W → ℝ) (g : V → V → ℝ) :
    (∑ x ∈ X, ∑ y ∈ X, g x y * dot Y v x y) =
      ∑ i ∈ Y, ∑ x ∈ X, ∑ y ∈ X, g x y * (v x i * v y i) := by
  simp only [dot,mul_sum]
  rw [sum_comm (s := Y)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem gram (X : Finset V) (Y : Finset W) (v : V → W → ℝ) (f : V → ℝ) :
    (∑ x ∈ X, ∑ y ∈ X, f x * f y * dot Y v x y) =
      ∑ i ∈ Y, (∑ x ∈ X, f x * v x i)^2 := by
  rw [columns X Y v (fun x y => f x * f y)]
  refine sum_congr rfl fun i _ => ?_
  rw [← squares X (fun x => f x * v x i)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma first (X : Finset V) (Y : Finset W) (v : V → W → ℝ) :
    0 ≤ ∑ x ∈ X, ∑ y ∈ X, dot Y v x y := by
  have h := gram X Y v (fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  exact sum_nonneg fun _ _ => sq_nonneg _
#print axioms self
#print axioms gram
#print axioms first
end Bounds560.Code
