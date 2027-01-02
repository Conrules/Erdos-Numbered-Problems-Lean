import ErdosGraph3.SplitModelRestrict

/-!
# All marked tests from one duplicated model

Projecting to the first draw removes the auxiliary list. The
marked comparison then pulls back to the original recursive
block of vertices and its prescribed law.
-/

noncomputable section
namespace Bounds562.Star.Model
open Finset SimpleGraph Real
open scoped Classical

open Split Delete Attach

variable {I X V Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype V] [Fintype Y]
  {μ ν : Law V} {σ : Law X} {F : X → V → ℝ} {c p q e b η ε L H D R : ℝ}
  {S : I → Law Y} {Z O : Finset I} {W : V → ℝ} {P : X → Prop}

open Copies
variable {Q : Type} [Fintype Q] [DecidableEq Q] {R₀ : Q → Law X}
  {K : Q → X → V → ℝ} {F₀ : ((Q → X) × (Q → X)) → V → ℝ}
  {M : Expansion I Y ((productLaw R₀).prod (productLaw R₀)) μ F₀}

namespace Slots

variable (s : Slots M K)

theorem marked {B : (Q → X) → V → Prop} {g : (Q → X) → ℝ}
    (v : Limits M c b e) (n : ∀ x, 0 ≤ g x)
    (a : Mark M (fun x => B x.1) (fun x => g x.1))
    (i : a.i ∈ s.main) (j : a.j ∈ s.main) :
    Compare (productLaw R₀) (fun x => avg μ (kernel K x) (B x)) g c b e := by
  exact project (τ := productLaw R₀) (sub_test M s.span s.main_subset s.full v
    (fun x => n x.1) (a.restrict s.span s.main_subset s.full i j))

end Slots

section

open Copies Trial

variable {A : Request X} {E : SimpleGraph X} {t : Receiver A σ E}
  {T : Laws X A.k} {K : idx A.k → X → V → ℝ}
  {F₀ : ((idx A.k → X) × (idx A.k → X)) → V → ℝ}
  {M : Expansion I Y ((productLaw (entry A.k T)).prod (productLaw (entry A.k T))) μ F₀}
  {J : Type} {D : J → Block X A.k → V → Prop}

structure Location (s : Slots M K) (t : Receiver A σ E)
    (B : Block X A.k → V → Prop) where
  i : idx A.k
  j : idx A.k
  a : Mark M (fun x => B (pack A.k x.1))
    (fun x => Screen.response t.τ t.G t.B (x.1 i) (x.1 j))
  loc1 : a.i = s.first i
  loc2 : a.j = s.first j

theorem flags (s : Slots M K) (v : Limits M c b e)
    (d : ∀ j, Location s t (D j)) :
    Marked μ T K D t.τ t.G t.B c b e := by
  intro j
  obtain ⟨i,l,a,r,z⟩ := d j
  have ne : i ≠ l := fun eq => a.diff (r.trans ((congrArg s.first eq).trans z.symm))
  have f := s.marked (B := fun x => D j (pack A.k x)) (g := fun x =>
    Screen.response t.τ t.G t.B (x i) (x l)) v
    (fun x => mean_nonneg _ fun y => mul_nonneg
      (mul_nonneg (t.there.pos (x i) y) (t.there.pos (x l) y))
      (t.mask _ _ _).1)
    a (r.symm ▸ s.first_mem i) (z.symm ▸ s.first_mem l)
  refine ⟨i,l,ne,?_⟩
  have g := f.pull
  simp only [repack] at g
  exact g

end

#print axioms Slots.marked
#print axioms flags
end Bounds562.Star.Model
