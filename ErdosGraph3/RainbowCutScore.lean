import ErdosGraph3.RainbowSquareRectangles

/-!
# Erdős 810. Measuring the excess over half density

Use the signed excess over a fixed threshold slightly
above one half. It is additive in the rows and in the
columns. Only the number of available colours and the
size of the column set are bounded a priori.
-/

noncomputable section
namespace Bounds810.Cuts
open Finset SimpleGraph Filter
open scoped Classical

variable {X Y : Type*} {n : ℕ} {R : X → Y → Prop} {c : X → Y → Fin n}
  {A S D : Finset X} {B T C : Finset Y} {i : Fin n}
  {θ r μ ρ ε δ : ℝ}

def excess (R : X → Y → Prop) (θ : ℝ) (A : Finset X) (B : Finset Y) :=
  2*weight R A B - (1+θ)*(#A:ℝ)*#B

def fee (R : X → Y → Prop) (θ : ℝ) (B : Finset Y) (x : X) :=
  2*degreeIn R B x - (1+θ)*(#B:ℝ)

lemma rows_sum (R : X → Y → Prop) (θ : ℝ) (A : Finset X) (B : Finset Y) :
    (∑ x ∈ A, fee R θ B x) = excess R θ A B := by
  simp only [fee,sum_sub_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,
    excess,weight_sum]
  ring

lemma split_rows (R : X → Y → Prop) (θ : ℝ) (A S : Finset X) (B : Finset Y) :
    excess R θ (A ∩ S) B + excess R θ (A \ S) B = excess R θ A B := by
  simp only [← rows_sum]
  exact sum_inter_add_sum_sdiff _ _ _

lemma split_cols (h : T ⊆ B) (R : X → Y → Prop) (θ : ℝ) (A : Finset X) :
    excess R θ A T + excess R θ A (B \ T) = excess R θ A B := by
  have d : (#(B \ T):ℝ) + #T = #B := by exact_mod_cast card_sdiff_add_card_eq_card h
  unfold excess
  linarith only [split_weight h R A,congrArg (fun q => (1+θ)*(#A:ℝ)*q) d]

lemma excess_le (R : X → Y → Prop) (h : 0 ≤ θ) (A : Finset X) (B : Finset Y) :
    excess R θ A B ≤ (#A:ℝ)*#B := by
  unfold excess
  linarith only [weight_le R A B,mul_nonneg h (show 0 ≤ (#A:ℝ)*#B by positivity)]

#print axioms rows_sum
#print axioms split_rows
#print axioms split_cols
#print axioms excess_le
end Bounds810.Cuts
