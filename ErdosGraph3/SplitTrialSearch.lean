import ErdosGraph3.SplitTrialDecision

/-!
# Combining the screen tests and the termination argument

A search needs a valid initial state. Every valid state either
has an immediate paid update or supplies a proposal for which
any single failed test yields another paid update. Constructing
such states and trials is an explicit outstanding hypothesis.
-/

noncomputable section
namespace Bounds562.Trial
open Finset Real Split Bounds562.Star Bounds562.Star.Screen Game.Site
open scoped Classical

variable {X : Type} [Fintype X] {μ ζ ξ : Law X}
  {E J : SimpleGraph X} {g : Prop}

variable {A : Request X}

variable {S : X → Prop} {m : ℕ}

def Proposal (A : Request X) (g : Prop) :=
  ∃ μ : Law X, Dom (A.U-1) μ A.input ∧
    ∃ (m : ℕ) (D : Fin m → X → Prop), (∑ i, pr μ (outside (D i))) ≤ 1/2 ∧
      Prepared A g μ (fun x => ∀ i, D i x)

theorem Proposal.check (t : Proposal A g) (h : ¬g) (l : 0 ≤ A.M) : Result A := by
  obtain ⟨μ,u,m,D,s,y⟩ := t
  obtain ⟨ζ,v,w⟩ := Star.Screen.select μ D s
  exact y.check h l u v (fun x j i => w i x j)

def further (P : Cost) {I : Type} (tree : I → Game.Tree) (valid : I → Prop) (x : I) :=
  ∃ y, valid y ∧ Motion P (tree y) (tree x)

def Search (A : Request X) : Prop :=
  0 ≤ A.M ∧ ∃ (P : Cost) (I : Type) (tree : I → Game.Tree) (valid : I → Prop),
    (∃ x, valid x) ∧ ∀ x, valid x →
      further P tree valid x ∨ Proposal A (further P tree valid x)

theorem Search.result (t : Search A) : Result A := by
  obtain ⟨l,P,I,tree,h,⟨x,z⟩,u⟩ := t
  have j : ∀ i, h i → ¬Result A → further P tree h i := by
    intro i v w
    rcases u i v with y|a
    · exact y
    by_contra g
    exact w (a.check g l)
  obtain ⟨_,_,r⟩ := stop (P := P) tree h (fun _ => Result A) x z j
  exact r

#print axioms Proposal.check
#print axioms Search.result
end Bounds562.Trial
