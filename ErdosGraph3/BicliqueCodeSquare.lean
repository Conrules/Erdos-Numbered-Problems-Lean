import ErdosGraph3.BicliqueCodeGram

/-!
# Second moments with arbitrary row weights

Expand against one column and apply the Gram identity.
Keeping only the contribution from the same column
uses the fact that every entry has square one.
-/

noncomputable section
namespace Bounds560.Code
open Finset Real
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y : Finset W} {v : V → W → ℝ}
  {x y : V} {i j : W} {a b c d t u r p q z : ℝ}

theorem weighted_square (s : Signs v) (X : Finset V) (Y : Finset W) (f : V → ℝ) :
    (#Y:ℝ) * (∑ x ∈ X, f x)^2 ≤
      ∑ x ∈ X, ∑ y ∈ X, f x * f y * dot Y v x y ^ 2 := by
  have h (i : W) (j : i ∈ Y) :
      (∑ x ∈ X, f x)^2 ≤
        ∑ x ∈ X, ∑ y ∈ X, (f x*v x i)*(f y*v y i)*dot Y v x y := by
    rw [gram X Y v (fun x => f x * v x i)]
    refine le_trans ?_ (single_le_sum (f := fun a => (∑ x ∈ X, f x*v x i*v x a)^2)
      (fun _ _ => sq_nonneg _) j)
    simp only [mul_assoc,←sq,s _,mul_one,le_refl]
  have l := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at l
  refine l.trans_eq ?_
  simp only [sq,←mul_assoc]
  rw [columns X Y v (fun x y => f x*f y*dot Y v x y)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

lemma second (s : Signs v) (X : Finset V) (Y : Finset W) :
    (#Y:ℝ) * (#X:ℝ)^2 ≤ ∑ x ∈ X, ∑ y ∈ X, dot Y v x y ^ 2 := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,one_mul] using weighted_square s X Y (fun _ => 1)
#print axioms weighted_square
#print axioms second
end Bounds560.Code
