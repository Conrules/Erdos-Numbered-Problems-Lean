import ErdosGraph3.SplitModelIncident

/-!
# Uniform deletion on all sublists of a model

Inducing on the centre and any selection of leaves preserves all
analytic input data. The centre coordinates keep their prior law
and normalization. The sublist product needs only a pointwise bound
by the induced factors.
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

def arm (i : I) (x : I → Y) :=
  layers M.K (touch M.T i) x * layers M.G (touch M.U i) x

def spans := ∀ j, j ∈ M.C.Z ∨ j ∈ M.C.O

def Dominated (P : Finset I) (K : X → V → ℝ) :=
  ∀ x, K (M.C.leaf x) (M.C.old x) ≤ ∏ i ∈ P, arm M i x

theorem core_nonneg (x : I → Y) : 0 ≤ M.W (M.C.old x) := by
  rw [M.centre]
  exact mul_nonneg (mul_nonneg (M.mask.2 x).1
    ((M.tests.simple.mono (filter_subset _ _)).nonneg x))
    ((M.tests.graph.simple.mono (filter_subset _ _)).nonneg x)

theorem selected (c : spans M) (s : P₀ ⊆ M.C.Z)
    (r : Dominated M P₀ F₁) (x : I → Y) :
    M.W (M.C.old x) * F₁ (M.C.leaf x) (M.C.old x) ≤
      M.h x * layers M.K (host M.T (M.C.O ∪ P₀)) x *
        layers M.G (host M.U (M.C.O ∪ P₀)) x := by
  apply (mul_le_mul_of_nonneg_left (r x) (core_nonneg M x)).trans_eq
  rw [M.centre,factor M.leaves.2 c M.C.disjoint s,factor M.leaves.1 c M.C.disjoint s]
  simp only [arm,prod_mul_distrib]
  ring

def submodel (c : spans M) (s : P₀ ⊆ M.C.Z) (r : Dominated M P₀ F₁) :
    Expansion I Y σ μ F₁ where
  S := M.S
  ν := M.ν
  C := M.C
  W := M.W
  q := M.q
  tilt := M.tilt
  U := host M.U (M.C.O ∪ P₀)
  T := host M.T (M.C.O ∪ P₀)
  G := M.G
  K := M.K
  L := M.L
  D := M.D
  p := M.p
  η := M.η
  ε := M.ε
  tests := induced M.tests _
  leaves := ⟨fun e h => M.leaves.1 e (mem_filter.mp h).1,
    fun e h => M.leaves.2 e (mem_filter.mp h).1⟩
  h := M.h
  support := M.support
  mask := M.mask
  centre x := by
    rw [host_id _ subset_union_left,host_id _ subset_union_left]
    exact M.centre x
  full := selected M c s r

#print axioms selected
#print axioms submodel
end Bounds562.Star.Model
