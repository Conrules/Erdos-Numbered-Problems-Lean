import ErdosGraph3.SplitAttachInstall
import ErdosGraph3.SplitTrialDecision

/-!
# Linking a failed rarity test to a finite joint law

A failed child test creates a law on the entire enlarged tuple when
the receiver has the specified centre estimates. The centre and its
marked tests still have to be supplied. We record the precise data
an update of the search can use.
-/

noncomputable section
namespace Bounds562.Star.Attach
open Finset SimpleGraph Real
open scoped Classical

open Split Copies Trial

variable {X V J : Type} [Fintype X] [Fintype V] [Fintype J]
  {A : Request X} {σ : Law X} {E : SimpleGraph X} {t : Receiver A σ E}
  {T : Laws X A.k} {U : Block X A.k → Prop} {W : Block X A.k → ℝ}
  {a : ℝ}

def Facility (V J : Type) [Fintype V] [Fintype J] (t : Receiver A σ E) :=
  ∀ T : Laws X A.k, Fits (A.r+2) t.ρ A.k T → Screen.OnScreen T t.S →
    Nonempty (Centre V J t T)

def Placement (V J : Type) [Fintype V] [Fintype J] (t : Receiver A σ E) :=
  ∃ T : Laws X A.k, Fits (A.r+2) t.ρ A.k T ∧ Screen.OnScreen T t.S ∧
  ∃ W : Block X A.k → ℝ, Bundle A.family A.d A.k T W ∧
    ∀ Z : Centre V J t T, ∃ ρ, Installed Z W ρ

theorem place (V J : Type) [Fintype V] [Fintype J] (m : 0 ≤ A.M) (h : Insertion t) :
    Placement V J t := by
  obtain ⟨T,s,p,W,z,U,b,r⟩ := h
  exact ⟨T,s,p,W,z,fun Z => Z.install m z b r⟩

theorem receive {ζ : Law X} (m : 0 ≤ A.M) (v : Dom 1 ζ σ)
    (p : Screen.passes ζ t.screen) (w : ¬ Rare A.family A.colour ζ A.r A.d A.k E)
    (f : Facility V J t) :
    ∃ T : Laws X A.k, Fits (A.r+2) t.ρ A.k T ∧ Screen.OnScreen T t.S ∧
      ∃ W : Block X A.k → ℝ, Bundle A.family A.d A.k T W ∧
        ∃ Z : Centre V J t T, ∃ ρ, Installed Z W ρ := by
  obtain ⟨T,s,h,W,z,j⟩ := place V J m (t.insert m v p w)
  obtain ⟨Z⟩ := f T s h
  exact ⟨T,s,h,W,z,Z,j Z⟩

theorem child {g : Prop} {S : X → Prop} (parent : SimpleGraph X)
    (m : 0 ≤ A.M) (valid : ∀ x, S x → t.screen x) (f : Facility V J t)
    (move : ∀ (T : Laws X A.k), Fits (A.r+2) t.ρ A.k T → Screen.OnScreen T t.S →
      ∀ W : Block X A.k → ℝ, Bundle A.family A.d A.k T W →
        ∀ Z : Centre V J t T, ∀ ρ, Installed Z W ρ → g) :
    Child A g σ S parent E := by
  refine Or.inr ⟨t,valid,?_⟩
  intro h
  obtain ⟨T,s,p,W,z,j⟩ := place V J m h
  obtain ⟨Z⟩ := f T s p
  obtain ⟨ρ,i⟩ := j Z
  exact move T s p W z Z ρ i

#print axioms receive
#print axioms child
end Bounds562.Star.Attach
