import ErdosGraph3.SplitModelArms

/-!
# Converting upper deletion into the two attachment tests

The same calculation works for arbitrary outside coordinates and
for a pair of independent leaf lists used in the higher moment. The
coefficients retain the actual normalizer of the centre distribution.
-/

noncomputable section
namespace Bounds562.Star.Model
open Finset SimpleGraph Real
open scoped Classical

open Split Delete Attach

variable {I X V Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype V] [Fintype Y]
  {μ ν : Law V} {σ : Law X} {F : X → V → ℝ} {c p q e b η ε L H D R : ℝ}
  {S : I → Law Y} {Z O : Finset I} {W : V → ℝ} {P : X → Prop}

variable (M : Expansion I Y σ μ F)

variable {B : X → V → Prop} {g : X → ℝ}

structure Precision (M : Expansion I Y σ μ F) (b H : ℝ) : Prop where
  coarse : mult M * M.q + mid M ≤ M.q * (1+b/2)
  sharp : fine M ≤ M.q * exp (-H)

theorem list_mask (h : Precision M b H) : Copies.Mask μ σ F b H := by
  intro P
  rw [← mask_avg]
  apply le_of_mul_le_mul_left _ M.tilt.pos
  rw [mul_add,← mul_assoc]
  exact (lists_upper M P).trans (add_le_add
    (mul_le_mul_of_nonneg_right h.coarse (pr_nonneg _ _)) h.sharp)

variable {M}

theorem marked_upper (a : Mark M B g) (P : X → Prop) :
    M.q * avg σ (fun x => avg μ (F x) (B x)) P ≤
    mult M * avg σ g P + mid M * pr σ P + fine M := by
  have h := M.tests.marked M.leaves a.left a.right a.diff a.fresh a.one a.two
    a.eqOne a.eqTwo (test_on M.C P) (test_bound M.C P) a.range
  simp only [a.ref,test_sum,leaf_avg] at h
  exact (marked_mass a P).trans h

theorem marked_test (a : Mark M B g) :
    Compare σ (fun x => avg μ (F x) (B x)) g (mult M/M.q) (mid M/M.q) (fine M/M.q) := by
  intro P
  have r := marked_upper a P
  have v := M.tilt.pos
  apply le_of_mul_le_mul_left _ v
  refine r.trans_eq ?_
  field_simp

theorem calibrate {f : X → ℝ} (t : Compare σ f g (mult M/M.q) (mid M/M.q) (fine M/M.q))
    (n : ∀ x, 0 ≤ g x) (c₀ : mult M ≤ M.q*c) (m₀ : mid M ≤ M.q*b)
    (f₀ : fine M ≤ M.q*e) : Compare σ f g c b e := by
  intro P
  have v := M.tilt.pos
  apply (t P).trans
  apply add_le_add
  · exact add_le_add (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ v).mpr (by rwa [mul_comm])) (avg_pos σ n P))
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ v).mpr (by rwa [mul_comm]))
        (pr_nonneg _ _))
  exact (div_le_iff₀ v).mpr (by rwa [mul_comm])

#print axioms list_mask
#print axioms marked_upper
#print axioms marked_test
#print axioms calibrate
end Bounds562.Star.Model
