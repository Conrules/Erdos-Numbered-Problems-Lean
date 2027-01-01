import ErdosGraph3.SplitTrialBoundary

/-!
# Testing one chosen input per nonempty level

Fix a single number of vertices and a single budget schedule.
In each colouring, one common weight family suffices. At each
nonempty level, select any one live input for which a split
can be established. Choices at adjacent levels need not be
compatible.
-/

noncomputable section
namespace Bounds562.Trial
open Finset Real Split Bounds562.Star Bounds562.Star.Screen Game.Site
open scoped Classical

open Early

variable {X : Type} [Fintype X] {σ μ : Law X}
  {Γ : Finset (SimpleGraph X)} {f : Finset X → Bool}
  {i s j n C N t q : ℕ} {M r h a b : ℝ}
  {P : Plan s M} {F : Family X M}

variable {f₀ : Finset (Fin N) → Bool} {F₀ : Family (Fin N) M}

def CanStep (F : Family X M) (f : Finset X → Bool) (P : Plan s M) (j n i : ℕ) :=
  AtLevel F f P j n (i+1) →
    ∃ σ Γ, Live F f P j n (n^s) (i+1) σ Γ ∧ Result (request F f P j n i σ Γ)

def CanSearch (F : Family X M) (f : Finset X → Bool) (P : Plan s M) (j n i : ℕ) :=
  AtLevel F f P j n (i+1) →
    ∃ σ Γ, Live F f P j n (n^s) (i+1) σ Γ ∧ Search (request F f P j n i σ Γ)

theorem CanSearch.step (z : CanSearch F f P j n i) : CanStep F f P j n i := by
  intro a
  obtain ⟨σ,Γ,h,u⟩ := z a
  exact ⟨σ,Γ,h,u.result⟩

theorem stuck_iff : Stuck F f P j n i ↔ ¬CanStep F f P j n i := by
  constructor
  · intro h t
    obtain ⟨σ,Γ,g,u⟩ := t h.1
    exact (h.2 σ Γ g).1 u
  intro h
  refine ⟨by by_contra k; exact h fun z => False.elim (k z),?_⟩
  intro σ Γ g
  have w : ¬Result (request F f P j n i σ Γ) := fun u => h fun _ => ⟨σ,Γ,g,u⟩
  exact ⟨w,fun y => w y.result⟩

def size (v : Config C s j n t) := ⌈4*exp (v.plan.radius s)⌉₊

def Target (v : Config C s j n t) :=
  ∀ f : Finset (Fin (size v)) → Bool, Step.Avoid f 3 n false → Step.Avoid f 3 n true →
    ∃ F : Family (Fin (size v)) (cap C t (depth C n t s)),
      ∀ i < s, CanStep F f v.plan j n i

theorem enough (v : Config C s j n t) (z : Target v) (g : n ≤ size v) :
    Bounds562.R 3 n ≤ size v := by
  rw [upper]
  intro f
  by_contra e
  have u : ∀ y, Step.Avoid f 3 n y := fun y S h w => e ⟨S,h,y,w⟩
  obtain ⟨F,p⟩ := z f (u false) (u true)
  obtain ⟨i,h,j⟩ := blocked v g (Nat.le_ceil _) (u true) (u false) F
  exact stuck_iff.mp j (p i h)

#print axioms CanSearch.step
#print axioms stuck_iff
#print axioms enough
end Bounds562.Trial
