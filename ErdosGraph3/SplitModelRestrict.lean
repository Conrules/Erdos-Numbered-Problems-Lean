import ErdosGraph3.SplitModelSuite

/-!
# Marked obstructions survive sublist restriction

For a mark with both of its leaf addresses retained, the outside
address and both incident edges are present in the induced model.
The reference response is unchanged.
-/

noncomputable section
namespace Bounds562.Star.Model
open Finset SimpleGraph Real
open scoped Classical

open Split Delete Attach

variable {I X V Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype V] [Fintype Y]
  {μ ν : Law V} {σ : Law X} {F : X → V → ℝ} {c p q e b η ε L H D R : ℝ}
  {S : I → Law Y} {Z O : Finset I} {W : V → ℝ} {P : X → Prop}

variable {M : Expansion I Y σ μ F}

variable {P₀ : Finset I} {F₁ : X → V → ℝ}

variable {B : X → V → Prop} {g : X → ℝ}

def Mark.restrict (a : Mark M B g) (c : spans M)
    (s : P₀ ⊆ M.C.Z) (r : Dominated M P₀ F₁) (i : a.i ∈ P₀) (j : a.j ∈ P₀) :
    Mark (submodel M c s r) B g where
  i := a.i
  j := a.j
  o := a.o
  J := a.J
  A := a.A
  left := a.left
  right := a.right
  diff := a.diff
  fresh := a.fresh
  one := mem_filter.mpr ⟨a.one,insert_subset
    (mem_union_left _ ((c a.o).resolve_left a.fresh))
    (singleton_subset_iff.mpr (mem_union_right _ i))⟩
  two := mem_filter.mpr ⟨a.two,insert_subset
    (mem_union_left _ ((c a.o).resolve_left a.fresh))
    (singleton_subset_iff.mpr (mem_union_right _ j))⟩
  eqOne := a.eqOne
  eqTwo := a.eqTwo
  range := a.range
  covers := a.covers
  ref := a.ref

theorem project {f : X → ℝ} {τ : Law Y}
    (t : Compare (σ.prod τ) (fun x => f x.1) (fun x => g x.1) c b e) :
    Compare σ f g c b e := by
  intro Q
  have h := t (fun x => Q x.1)
  rw [mask_avg,mask_avg,event,Star.split,Star.split,Star.split] at h
  simp only [mean_const] at h
  rw [mask_avg,mask_avg,event]
  exact h

#print axioms Mark.restrict
#print axioms project
end Bounds562.Star.Model
