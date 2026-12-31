import ErdosGraph3.PlaneTrimDelete
import ErdosGraph3.PlaneMeanUnion

/-!
# The two initial tail estimates

The expected number of sampled points on a block is np.
The upper threshold is e times this mean. For the lower
tail use the exponential moment with parameter −t.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T : Finset P}
  {U : Finset L} {m n k d q : ℕ} {p t r x y z : ℝ}

variable [Fintype L]

variable [Fintype P]
open Sample

def cap (n : ℕ) (p : ℝ) := exp 1 * (n*p)

lemma Family.too_many (h : Family A n) (i : L) (a : 0 ≤ p) (b : p ≤ 1) :
    chance p (fun S => i ∈ high A (cap n p) S) ≤ exp (-(n*p)) := by
  have e := tail (E := fun S => i ∈ high A (cap n p) S) a b
    (show Disjoint (∅ : Finset P) (A i) by simp) (x := cap n p) (t := 1)
    (fun S w => ⟨empty_subset _,by rw [one_mul]; exact (mem_high.mp w).le⟩)
  rw [card_empty,pow_zero,one_mul,h.uniform,cap] at e
  exact e.trans_eq (congrArg exp (by ring))

lemma Family.too_few (h : Family A n) (i : L) (a : 0 ≤ p) (b : p ≤ 1) (g : 0 ≤ t) (d : ℕ) :
    chance p (fun S => hits A S i < d) ≤ exp (n*p*(exp (-t)-1) + t*d) := by
  have e := tail (E := fun S => hits A S i < d) a b
    (show Disjoint (∅ : Finset P) (A i) by simp) (x := -t*d) (t := -t)
    (fun S w => ⟨empty_subset _,mul_le_mul_of_nonpos_left
      (by exact_mod_cast (show (A i ∩ S).card ≤ d from w.le)) (neg_nonpos.mpr g)⟩)
  rw [card_empty,pow_zero,one_mul,h.uniform,neg_mul,sub_neg_eq_add] at e
  exact e
#print axioms Family.too_many
#print axioms Family.too_few
end Bounds1159
