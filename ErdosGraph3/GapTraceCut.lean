import ErdosGraph3.GapTraceMixed

/-!
# The size of a two-coloured cut

Count all pairs across a closed red neighbourhood and
its complement by colour. If the graph is large relative
to the previous diagonal threshold, one part is small.
-/

noncomputable section
namespace RamseyGaps.Trace
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

lemma cut_sum (G : SimpleGraph V) (B T : Finset V) :
    (∑ y ∈ B, #(ball G T y)) + ∑ z ∈ T, #(near Gᶜ B z) = #T * #B := by
  rw [total,←sum_add_distrib]
  simp only [complement,sum_const,smul_eq_mul]

lemma cut (g : Avoid G S (m+1) (m+1)) (i : x ∈ S) :
    #(ball G S x) * #(near Gᶜ S x) + #(ball G S x) ≤ #S * diag (m+1) := by
  let B := ball G S x
  let T := near Gᶜ S x
  have r : (∑ y ∈ B, (#(ball G T y)+1)) ≤ ∑ _ ∈ B, diag (m+1) :=
    sum_le_sum fun _ j => cross_red g i j
  have b : (∑ z ∈ T, #(near Gᶜ B z)) ≤ ∑ _ ∈ T, diag (m+1) :=
    sum_le_sum fun _ j => cross_blue g i j
  have l := add_le_add r b
  rw [sum_add_distrib,add_right_comm,cut_sum,sum_const,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,← add_mul,complement,mul_comm] at l
  exact l

lemma minor (g : Avoid G S (m+1) (m+1)) (i : x ∈ S)
    (h : 576 * diag (m+1) ≤ 23 * (#S+1)) (t : #S < 24 * #(ball G S x)) :
    24 * #(near Gᶜ S x) < #S := by
  by_contra! b
  have p := complement G S x
  have l := Nat.mul_le_mul_left (#S) h
  have r := cut g i
  have d := congrArg ((#S) * ·) p
  nlinarith only [l,r,t,b,d]
#print axioms cut
#print axioms minor
end RamseyGaps.Trace
