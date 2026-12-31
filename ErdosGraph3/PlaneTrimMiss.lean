import ErdosGraph3.PlaneTrimGroup

/-!
# Only three ways to miss a block

After the deletion a missed block was overfull, initially
contained fewer than d sampled points, or has a certificate
of d overfull neighbours. The upper bound is uniform over
the blocks and their intersection patterns.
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

def exceptional (A : L → Finset P) (i : L) (x : ℝ) (d : ℕ) (S : Finset P) :=
  i ∈ missed A (trim A x S) ∧ i ∉ high A x S ∧ d ≤ hits A S i

def rate (n d : ℕ) (p t : ℝ) :=
  exp (-(n*p)) + (exp (n*p*(exp (-t)-1)+t*d) +
    ((n:ℝ)^2)^d * (p^d*exp (d+(d:ℝ)^2-d*(n*p))))

theorem Family.exceptional_bound (h : Family A n) (a : 0 ≤ p) (b : p ≤ 1) (i : L) (d : ℕ) :
    chance p (exceptional A i (cap n p) d) ≤
      ((n:ℝ)^2)^d * (p^d*exp (d+(d:ℝ)^2-d*(n*p))) := by
  refine (union_bound a b (groups A i d) (witness A i (cap n p))
    (E := exceptional A i (cap n p) d) (fun _ e => h.witnesses e.1 e.2.1 e.2.2)
    (fun _ w => h.one_group a b w)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.groups_bound i d) (by positivity)

theorem Family.miss_bound (h : Family A n) (a : 0 ≤ p) (b : p ≤ 1)
    (g : 0 ≤ t) (i : L) (d : ℕ) :
    chance p (fun S => i ∈ missed A (trim A (cap n p) S)) ≤ rate n d p t := by
  let E (S : Finset P) := i ∈ missed A (trim A (cap n p) S) ∧ i ∉ high A (cap n p) S
  have w : chance p E ≤ chance p (fun S => hits A S i < d) +
      chance p (exceptional A i (cap n p) d) := by
    apply pair a b
    intro S e
    exact or_iff_not_imp_left.mpr fun l => ⟨e.1,e.2,le_of_not_gt l⟩
  refine le_trans ?_ (add_le_add (h.too_many i a b)
    (w.trans (add_le_add (h.too_few i a b g d) (h.exceptional_bound a b i d))))
  exact pair a b fun _ e => or_iff_not_imp_left.mpr fun l => ⟨e,l⟩
#print axioms Family.exceptional_bound
#print axioms Family.miss_bound
end Bounds1159
