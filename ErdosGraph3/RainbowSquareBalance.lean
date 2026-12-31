import ErdosGraph3.RainbowSquareCross

/-!
# How a bound at a smaller scale feeds the next one

For a colour of size s, its s rows split into an
s by s square and an s by (b−s) rectangle. The latter
always has side sum b, independent of the colour.
We retain its full density bound when summing over
the colours.
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

variable {X Y : Type*} {n : ℕ} {R : X → Y → Prop} {c : X → Y → Fin n}
  {A : Finset X} {B : Finset Y} {x u : X} {y v : Y} {i j : Fin n}
  {ε δ z : ℝ}

def flank (R : X → Y → Prop) (c : X → Y → Fin n)
    (A : Finset X) (B : Finset Y) (i : Fin n) :=
  weight R (rows R c A B i) (B \ cols R c A B i)

lemma Latin.strip (t : Latin R c) (i : Fin n) :
    2 * weight R (rows R c A B i) B ≤
      (size R c A B i)^2 + size R c A B i + 2 * flank R c A B i := by
  rw [← split_weight (cols_sub (R := R) (c := c) (i := i) (A := A) (B := B))]
  unfold flank
  linarith only [t.internal A B i]

lemma Latin.estimate (t : Latin R c)
    (h : ∀ i, (1+z) * flank R c A B i ≤
      size R c A B i * (#B - size R c A B i) + ε*n^2) (p : 0 ≤ z) (i : Fin n) :
    (1+z)*weight R (rows R c A B i) B ≤
      (#B:ℝ)*size R c A B i - ((1-z)/2)*(size R c A B i)^2 +
        (1+z)/2*size R c A B i + ε*n^2 := by
  linarith only [h i,mul_le_mul_of_nonneg_left (t.strip (A := A) (B := B) i)
    (show 0 ≤ 1+z by positivity)]

theorem Latin.combined (t : Latin R c)
    (h : ∀ i, (1+z) * flank R c A B i ≤
      size R c A B i * (#B - size R c A B i) + ε*n^2) (p : 0 ≤ z) :
    (1+z)*(weight R A B)^2 ≤
      (#A:ℝ)*(#B * weight R A B - ((1-z)/2)*(∑ i, (size R c A B i)^2) +
        (1+z)/2*weight R A B + ε*n^3) := by
  have a := sum_le_sum (s := univ) fun i _ => t.estimate h p i
  simp only [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,sum_size,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at a
  have b := mul_le_mul_of_nonneg_left (t.row_second A B) (show 0 ≤ 1+z by positivity)
  linarith only [b,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) #A)]

#print axioms Latin.strip
#print axioms Latin.estimate
#print axioms Latin.combined
end Bounds810
