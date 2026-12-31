import ErdosGraph3.RainbowSquareMatching

/-!
# Two second moments for a partial Latin rectangle

The sum of full row weights over all the colour row
sets is exactly the row-degree second moment. The other
second moment counts pairs in a single colour.
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

variable {X Y K : Type*} {R : X → Y → Prop} {c : X → Y → K}
  {A : Finset X} {B : Finset Y} {x u : X} {y v : Y} {i j : K} {n : ℕ}

variable [Fintype K]

lemma sum_matching (R : X → Y → Prop) (c : X → Y → K)
    (A : Finset X) (B : Finset Y) (g : X × Y → ℝ) :
    (∑ i, ∑ p ∈ matching R c A B i, g p) = ∑ p ∈ cells R A B, g p :=
  sum_fiberwise_of_maps_to (show ∀ p ∈ cells R A B, c p.1 p.2 ∈ (univ : Finset K) from
    fun _ _ => mem_univ _) g

lemma sum_size (R : X → Y → Prop) (c : X → Y → K) (A : Finset X) (B : Finset Y) :
    ∑ i, size R c A B i = weight R A B := by
  simpa [size,weight] using sum_matching R c A B (fun _ => 1)

lemma Latin.sum_rows (t : Latin R c) (A : Finset X) (B : Finset Y) :
    ∑ i, weight R (rows R c A B i) B = ∑ x ∈ A, (degreeIn R B x)^2 := by
  have a (i : K) : weight R (rows R c A B i) B =
      ∑ p ∈ matching R c A B i, degreeIn R B p.1 := by
    rw [weight_sum,rows,sum_image t.row_inj]
  simp_rw [a]
  rw [sum_matching _ _ _ _ (fun p => degreeIn R B p.1),weighted _ _ _ (degreeIn R B)]
  simp only [sq]

lemma squares (A : Finset X) (f : X → ℝ) :
    (∑ x ∈ A, f x)^2 ≤ (#A:ℝ) * ∑ x ∈ A, (f x)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) f

lemma size_second (R : X → Y → Prop) (c : X → Y → K) (A : Finset X) (B : Finset Y) :
    (weight R A B)^2 ≤ (Fintype.card K:ℝ) * ∑ i, (size R c A B i)^2 := by
  simpa only [sum_size,card_univ] using squares univ (size R c A B)

lemma Latin.row_second (t : Latin R c) (A : Finset X) (B : Finset Y) :
    (weight R A B)^2 ≤ (#A:ℝ) * ∑ i, weight R (rows R c A B i) B := by
  rw [t.sum_rows]
  simpa only [← weight_sum] using squares A (degreeIn R B)

#print axioms sum_size
#print axioms Latin.sum_rows
#print axioms size_second
#print axioms Latin.row_second
end Bounds810
