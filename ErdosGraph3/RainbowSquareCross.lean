import ErdosGraph3.RainbowSquareMoments
import Mathlib.Tactic.NormNum

/-!
# At most half the off-diagonal cells in a colour block

Between two cells of a fixed colour at most one crossed
cell can be present. Applying this to every ordered pair
bounds the edge count in the corresponding square.
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

variable {X Y K : Type*} {R : X → Y → Prop} {c : X → Y → K}
  {A : Finset X} {B : Finset Y} {x u : X} {y v : Y} {i j : K} {n : ℕ}

lemma Latin.cross (t : Latin R c) {p q : X × Y}
    (a : p ∈ matching R c A B i) (b : q ∈ matching R c A B i) :
    unitAt R p.1 q.2 + unitAt R q.1 p.2 ≤ 1 + if q = p then 1 else 0 := by
  by_cases e : q = p
  · subst q
    have w := (mem_matching.mp a).2.2.1
    simp [unitAt,w]
  have h : ¬ (R p.1 q.2 ∧ R q.1 p.2) := by
    intro w
    obtain ⟨_,_,s,f⟩ := mem_matching.mp a
    obtain ⟨_,_,u,g⟩ := mem_matching.mp b
    exact e (t.row_inj b a (t.opp u s w.2 w.1 (g.trans f.symm)))
  simp only [unitAt,if_neg e]
  by_cases u : R p.1 q.2
  · have v : ¬R q.1 p.2 := fun r => h ⟨u,r⟩
    simp [u,v]
  rw [if_neg u]
  split <;> norm_num

lemma Latin.internal (t : Latin R c) (A : Finset X) (B : Finset Y) (i : K) :
    2 * weight R (rows R c A B i) (cols R c A B i) ≤
      (size R c A B i)^2 + size R c A B i := by
  let M := matching R c A B i
  have u : weight R (rows R c A B i) (cols R c A B i) =
      ∑ p ∈ M, ∑ q ∈ M, unitAt R p.1 q.2 := by
    rw [weight_sum,rows,sum_image t.row_inj]
    exact sum_congr rfl fun p _ => by rw [degreeIn,cols,sum_image t.col_inj]
  have w := sum_le_sum (s := M) fun p hp =>
    sum_le_sum (s := M) fun q hq => t.cross hp hq
  simp only [sum_add_distrib] at w
  rw [sum_comm (f := fun p q : X × Y => unitAt R q.1 p.2)] at w
  have d : (∑ p ∈ M, ∑ q ∈ M, (if q = p then (1:ℝ) else 0)) = #M := by
    rw [sum_congr rfl (show ∀ p ∈ M, (∑ q ∈ M, if q = p then (1:ℝ) else 0) = 1 from
      fun p hp => by rw [sum_ite_eq',if_pos hp])]
    simp
  rw [d] at w
  simp only [sum_const,nsmul_eq_mul,mul_one] at w
  rw [u]
  change _ ≤ (#M:ℝ)^2 + #M
  linarith only [w]

#print axioms Latin.cross
#print axioms Latin.internal
end Bounds810
