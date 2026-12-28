import ErdosGraph3.Q3Links

/-!
# Summing over endpoint pairs

The sum of the two part sizes in each link contributes the edge count
times the order of the graph. The products of the part sizes contribute
exactly the square of the edge count before excluding the endpoints.
-/

noncomputable section
namespace Bounds567.Cube
open Finset Real
open scoped Classical

variable {V : Type*} {A B : Finset V} {E F : V → V → Prop} {p q : V × V}

open SimpleGraph
variable {G : SimpleGraph V} {w : ℝ}

def expr (a b w : ℝ) := (a+b)*w + w^3 + a*b

lemma expr_le {a b c d : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (ac : a ≤ c) (bd : b ≤ d) : expr a b w ≤ expr c d w := by
  unfold expr
  exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_right (add_le_add ac bd) hw) _)
    (mul_le_mul_of_nonneg_left bd ha |>.trans (mul_le_mul_of_nonneg_right ac hd))

lemma through_bound (dis : Disjoint A B) (no : ¬ Q3 ⊑ G)
    (hw : 0 ≤ w) (hp : p ∈ A ×ˢ B) :
    (#(through G.Adj A B p):ℝ) * w ≤
      16 * expr #(col G.Adj A p.2) #(row G.Adj B p.1) w := by
  rw [through_eq]
  obtain ⟨a,b⟩ := mem_product.mp hp
  refine ((no_six_link dis no a b).bound hw).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact expr_le hw (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (card_le_card (erase_subset _ _)))
    (Nat.cast_le.mpr (card_le_card (erase_subset _ _)))

lemma expr_sum (A B : Finset V) (u v : V → ℝ) (w : ℝ) :
    ∑ p ∈ A ×ˢ B, expr (v p.2) (u p.1) w =
      ((#A:ℝ) * (∑ y ∈ B, v y) + (#B:ℝ) * (∑ x ∈ A, u x))*w +
      (#A:ℝ) * #B * w^3 + (∑ y ∈ B, v y)*(∑ x ∈ A, u x) := by
  rw [Finset.sum_product]
  simp only [expr,sum_add_distrib,← Finset.sum_mul,sum_const,nsmul_eq_mul,← Finset.mul_sum]

theorem path_upper (dis : Disjoint A B) (no : ¬ Q3 ⊑ G) (hw : 0 ≤ w) :
    (paths G.Adj A B:ℝ) * w ≤ 16 * (((#A:ℝ) + #B) * #(grid G.Adj A B) * w +
      (#A:ℝ) * #B * w^3 + (#(grid G.Adj A B):ℝ)^2) := by
  rw [paths,Nat.cast_sum,Finset.sum_mul]
  refine le_trans (sum_le_sum (fun _ hp => through_bound dis no hw hp)) ?_
  rw [← Finset.mul_sum,expr_sum A B (fun x => #(row G.Adj B x)) (fun y => #(col G.Adj A y))]
  simp only [← Nat.cast_sum,← grid_rows,← grid_cols]
  exact le_of_eq (by ring)

#print axioms expr_sum
#print axioms path_upper
end Bounds567.Cube
