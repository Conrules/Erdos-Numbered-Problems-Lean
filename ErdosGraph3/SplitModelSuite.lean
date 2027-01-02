import ErdosGraph3.SplitModelSlots

/-!
# All repeated-list tests from disjoint addresses

The error schedule of the full model suffices for every sublist
and for the case where the second draw is unused. No change of
the centre distribution is needed.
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

include s in
theorem suite {n : ℕ} (size : Fintype.card Q = n) (l : 0 ≤ L)
    (cap : ∀ i x v, K i x v ≤ exp L) (z : Precision M b H) :
    Suite μ R₀ K n L b H := by
  refine ⟨size,l,fun i x v => ⟨s.pn i x v,cap i x v⟩,?_⟩
  intro A B _
  exact sub_mask M s.span (s.selected A B) (s.product A B) z

def main := (univ : Finset Q).map s.first

theorem main_subset : s.main ⊆ M.C.Z := by
  intro x h
  obtain ⟨i,_,rfl⟩ := mem_map.mp h
  exact s.first_leaf i

theorem first_mem (i : Q) : s.first i ∈ s.main :=
  mem_map.mpr ⟨i,mem_univ i,rfl⟩

theorem full : Dominated M s.main (fun x => kernel K x.1) := by
  intro x
  rw [main,prod_map]
  exact prod_le_prod (fun i _ => s.pn i ((M.C.leaf x).1 i) (M.C.old x))
    (fun i _ => s.cap1 i x)

end Slots

#print axioms Slots.suite
#print axioms Slots.full
end Bounds562.Star.Model
