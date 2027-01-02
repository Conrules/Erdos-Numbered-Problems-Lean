import ErdosGraph3.SplitMomentLocal

/-!
# From local product descriptions to signed kernels

At each tested duplication a layout records a pointwise
embedding into a product of pair and triple factors. The only
integral tests in these data are local tests on these factors.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {I : Type} [Fintype I] [DecidableEq I]
  {w : S → ℝ} {μ : S → X → ℝ} {ν : S → Y → ℝ} {τ : S → Z → ℝ}
  {D : Finset (Finset I)} {J : Finset I} {K δ θ : ℝ}

variable {G : S → X → Y → ℝ} {A : Switch S X Y I}

def Described (w : S → ℝ) (μ : S → X → ℝ) (ν : S → Y → ℝ)
    (G : S → X → Y → ℝ) (δ θ : ℝ) :=
  ∃ (L D : ℝ) (a : ∀ s i, 0 ≤ μ s i) (b : ∀ s j, 0 ≤ ν s j)
      (p : ∀ s i j, 0 ≤ G s i j),
    LocalTests w (dataNet μ ν G a b p) L D δ θ

theorem Described.counted (h : Described w μ ν G δ θ) : Counted w μ ν G δ θ := by
  obtain ⟨l,d,a,b,p,t⟩ := h
  exact ⟨l,d,a,b,p,t.outside,t.cap,t.precise,t.coarse⟩

def Switch.Local (A : Switch S X Y I) (w : S → ℝ) (μ : S → X → ℝ)
    (ν : S → Y → ℝ) (δ θ : ℝ) :=
  ∀ x, Described w μ ν (A.useAt x) δ θ

omit [DecidableEq I] in
theorem Switch.Local.counts (h : A.Local w μ ν δ θ) :
    A.Counts w μ ν δ θ := fun x => (h x).counted

#print axioms Described.counted
#print axioms Switch.Local.counts
end Bounds562.Cubic
