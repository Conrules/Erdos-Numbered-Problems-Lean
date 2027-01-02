import ErdosGraph3.SplitModelSubset

/-!
# Monotone precision bounds for arbitrary sublists

All submodels inherit the same upper tests. This avoids assigning
new tolerances or constructing a new product model for each pair of
subsets in the repeated-list estimate.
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

variable {P₀ : Finset I} {F₁ : X → V → ℝ}

theorem smaller (c : spans M) (s : P₀ ⊆ M.C.Z) (r : Dominated M P₀ F₁) :
    mult (submodel M c s r) ≤ mult M ∧ mid (submodel M c s r) ≤ mid M ∧
      fine (submodel M c s r) ≤ fine M := by
  have i := card_le_card (show host M.U (M.C.O ∪ P₀) ⊆ M.U from filter_subset _ _)
  have j := card_le_card (show host M.T (M.C.O ∪ P₀) ⊆ M.T from filter_subset _ _)
  have a := M.tests.graph
  exact ⟨mult_mono a.mult i j,mid_mono a.mult M.tests.middle M.tests.pos i j,
    fine_mono a.mult M.tests.middle a.sharp a.pos M.tests.pos i j⟩

theorem sub_mask (c : spans M) (s : P₀ ⊆ M.C.Z) (r : Dominated M P₀ F₁)
    (v : Precision M b H) : Copies.Mask μ σ F₁ b H := by
  obtain ⟨a,u,g⟩ := smaller M c s r
  exact list_mask (submodel M c s r)
    ⟨(add_le_add (mul_le_mul_of_nonneg_right a M.tilt.pos.le) u).trans v.coarse,
      g.trans v.sharp⟩

structure Limits (M : Expansion I Y σ μ F) (c b e : ℝ) : Prop where
  main : mult M ≤ M.q*c
  middle : mid M ≤ M.q*b
  sharp : fine M ≤ M.q*e

theorem sub_test (z : spans M) (s : P₀ ⊆ M.C.Z) (r : Dominated M P₀ F₁)
    (v : Limits M c b e) {B : X → V → Prop} {g : X → ℝ}
    (n : ∀ x, 0 ≤ g x) (a : Mark (submodel M z s r) B g) :
    Compare σ (fun x => avg μ (F₁ x) (B x)) g c b e := by
  obtain ⟨u,w,j⟩ := smaller M z s r
  exact calibrate (marked_test a) n (u.trans v.main) (w.trans v.middle) (j.trans v.sharp)

#print axioms smaller
#print axioms sub_mask
#print axioms sub_test
end Bounds562.Star.Model
