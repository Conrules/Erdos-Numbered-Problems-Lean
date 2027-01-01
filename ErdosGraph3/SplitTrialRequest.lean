import ErdosGraph3.SplitScreenIntersection
import ErdosGraph3.SplitCreditCount

/-!
# The local data required for testing one split

A request fixes the weight family, laws, clique size, input
classes and all budgets. A receiver stores only the numerical
pair transfer hypotheses. No part of the definition asserts
that a receiver exists or that a trial can always be installed.
-/

noncomputable section
namespace Bounds562.Trial
open Finset Real Split Bounds562.Star Bounds562.Star.Screen Game.Site
open scoped Classical

variable {X : Type} [Fintype X] {μ ζ ξ : Law X}
  {E J : SimpleGraph X} {g : Prop}

structure Request (X : Type) [Fintype X] where
  M : ℝ
  family : Family X M
  colour : Finset X → Bool
  input : Law X
  classes : Finset (SimpleGraph X)
  n : ℕ
  k : ℕ
  U : ℝ
  r : ℝ
  b : ℝ
  h : ℝ
  d : ℝ
  δ : ℝ

def Result (A : Request X) :=
  ∃ ζ : Law X, Dom A.U ζ A.input ∧
    ∀ E ∈ A.classes, ∃ (J : SimpleGraph X) (G : Fin A.n → SimpleGraph X),
      Cut A.family A.colour A.input ζ A.U A.r A.b A.h A.d A.δ A.k E J G

variable {A : Request X}

structure Receiver (A : Request X) (μ : Law X) (E : SimpleGraph X) where
  ν : Law X
  ρ : Law X
  τ : Law X
  F : X → X → ℝ
  G : X → X → ℝ
  B : X → X → X → ℝ
  S : X → Prop
  L : ℝ
  H : ℝ
  η : ℝ
  a : ℝ
  tolerance : ℝ
  here : Pair μ ν F
  there : Pair ρ τ G
  upper : ∀ x y, G x y ≤ exp L
  pos : 0 < η
  small : η ≤ 1
  mask : ∀ x z y, 0 ≤ B x z y ∧ B x z y ≤ 1
  prior : pr ρ (outside S) ≤ tolerance
  close : gap μ ν F ρ τ G ≤ tolerance*η/4
  sharp : Tests ρ τ G S A.r H
  price : Star.Screen.price A.k L A.M A.d η ≤ H
  child : Inactive E ν F B a
  scale : 2*η ≤ a

def Receiver.screen (t : Receiver A μ E) := Star.Screen.screen μ t.ρ t.ν t.τ t.F t.G t.S t.η

theorem Receiver.loss (t : Receiver A μ E) : pr μ (outside t.screen) ≤ 2*t.tolerance :=
  t.here.screen_loss t.there t.pos t.small t.prior t.close

#print axioms Receiver.loss
end Bounds562.Trial
