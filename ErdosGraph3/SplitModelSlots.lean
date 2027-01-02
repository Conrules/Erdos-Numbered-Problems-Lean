import ErdosGraph3.SplitModelUniform

/-!
# Two disjoint leaf lists in one product model

Each occurrence of a leaf has its own address and its own arm
of pair and triple factors. The indices used in the two draws
may overlap, since all their addresses are different.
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

structure Slots (M : Expansion I Y ((productLaw R₀).prod (productLaw R₀)) μ F₀)
    (K : Q → X → V → ℝ) where
  first : Q ↪ I
  second : Q ↪ I
  first_leaf : ∀ i, first i ∈ M.C.Z
  second_leaf : ∀ i, second i ∈ M.C.Z
  apart : ∀ i j, first i ≠ second j
  span : spans M
  cap1 : ∀ i x, K i ((M.C.leaf x).1 i) (M.C.old x) ≤ arm M (first i) x
  cap2 : ∀ i x, K i ((M.C.leaf x).2 i) (M.C.old x) ≤ arm M (second i) x
  pn : ∀ i x v, 0 ≤ K i x v

namespace Slots

variable (s : Slots M K)

def sel (A B : Finset Q) := A.map s.first ∪ B.map s.second

theorem separate (A B : Finset Q) : Disjoint (A.map s.first) (B.map s.second) := by
  rw [Finset.disjoint_left]
  intro i h t
  obtain ⟨j,_,rfl⟩ := mem_map.mp h
  obtain ⟨k,_,e⟩ := mem_map.mp t
  exact s.apart j k e.symm

theorem selected (A B : Finset Q) : s.sel A B ⊆ M.C.Z := by
  apply union_subset
  · intro x h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact s.first_leaf i
  intro x h
  obtain ⟨i,_,rfl⟩ := mem_map.mp h
  exact s.second_leaf i

theorem product (A B : Finset Q) :
    Dominated M (s.sel A B) (join (block K A) (block K B)) := by
  intro x
  rw [sel,prod_union (s.separate A B),prod_map,prod_map]
  have l := prod_le_prod (s := A)
    (fun i _ => s.pn i ((M.C.leaf x).1 i) (M.C.old x)) (fun i _ => s.cap1 i x)
  have r := prod_le_prod (s := B)
    (fun i _ => s.pn i ((M.C.leaf x).2 i) (M.C.old x)) (fun i _ => s.cap2 i x)
  exact mul_le_mul l r (prod_nonneg fun i _ => s.pn i _ _)
    ((prod_nonneg fun i _ => s.pn i _ _).trans l)

end Slots

#print axioms Slots.product
end Bounds562.Star.Model
