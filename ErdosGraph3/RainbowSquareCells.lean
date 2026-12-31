import ErdosGraph3.RainbowSquareBase

/-!
# Edge counts on arbitrary rectangles

The row set and the column set can overlap or even
coincide. This lets us use the estimates on a symmetric
matrix without losing edges to a bipartition.
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

variable {X Y K : Type*} {R : X → Y → Prop} {c : X → Y → K}
  {A : Finset X} {B : Finset Y} {x u : X} {y v : Y} {i j : K} {n : ℕ}

def cells (R : X → Y → Prop) (A : Finset X) (B : Finset Y) :=
  (A ×ˢ B).filter (fun p => R p.1 p.2)

@[simp] lemma mem_cells : (x,y) ∈ cells R A B ↔ x ∈ A ∧ y ∈ B ∧ R x y := by
  simp [cells,and_assoc]

def weight (R : X → Y → Prop) (A : Finset X) (B : Finset Y) : ℝ :=
  #(cells R A B)

def unitAt (R : X → Y → Prop) (x : X) (y : Y) : ℝ := if R x y then 1 else 0

def degreeIn (R : X → Y → Prop) (B : Finset Y) (x : X) := ∑ y ∈ B, unitAt R x y

lemma weighted (R : X → Y → Prop) (A : Finset X) (B : Finset Y) (g : X → ℝ) :
    ∑ p ∈ cells R A B, g p.1 = ∑ x ∈ A, degreeIn R B x * g x := by
  rw [cells,sum_filter,sum_product]
  simp only [degreeIn,Finset.sum_mul,unitAt,ite_mul,one_mul,zero_mul]

lemma weight_sum (R : X → Y → Prop) (A : Finset X) (B : Finset Y) :
    weight R A B = ∑ x ∈ A, degreeIn R B x := by
  simpa [weight] using weighted R A B (fun _ => 1)

lemma weight_flip (R : X → Y → Prop) (A : Finset X) (B : Finset Y) :
    weight (flip R) B A = weight R A B := by
  rw [weight_sum,weight_sum]
  unfold degreeIn
  rw [sum_comm]
  rfl

lemma split_weight {C : Finset Y} (h : C ⊆ B) (R : X → Y → Prop) (A : Finset X) :
    weight R A C + weight R A (B \ C) = weight R A B := by
  simp only [weight_sum,← sum_add_distrib,degreeIn]
  exact sum_congr rfl fun x _ => by rw [add_comm,sum_sdiff h]

lemma weight_le (R : X → Y → Prop) (A : Finset X) (B : Finset Y) :
    weight R A B ≤ (#A:ℝ) * #B := by
  have h := card_le_card (show cells R A B ⊆ A ×ˢ B from filter_subset ..)
  rw [card_product] at h
  unfold weight
  exact_mod_cast h

lemma weight_nn (R : X → Y → Prop) (A : Finset X) (B : Finset Y) :
    0 ≤ weight R A B := Nat.cast_nonneg _

#print axioms weighted
#print axioms weight_sum
#print axioms weight_flip
#print axioms split_weight
#print axioms weight_le
end Bounds810
