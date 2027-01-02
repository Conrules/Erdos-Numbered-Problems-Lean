import ErdosGraph3.SplitAttachResponse
import ErdosGraph3.SplitAttachTilt

/-!
# The receiving centre for a failed sparse test

A centre specifies the kernels and forbidden events, including the
one-sided tests required for insertion. Its law can be the full old
tuple with all copies of a future. It need not be independent of the
input list of leaf laws.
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

structure Centre (V J : Type) [Fintype V] [Fintype J] (t : Receiver A σ E)
    (T : Laws X A.k) where
  μ : Law V
  K : idx A.k → X → V → ℝ
  D : J → Block X A.k → V → Prop
  L : ℝ
  H : ℝ
  b : ℝ
  R : ℝ
  c : ℝ
  u : ℝ
  e : ℝ
  suite : Suite μ (entry A.k T) K (2^A.k) L b H
  pos : 0 < b
  small : b ≤ 1
  sharp : price (tune (2^A.k)) (2^A.k) L b R ≤ H
  leaf : ready μ A.k K b T
  marks : Marked μ T K D t.τ t.G t.B c u e
  cn : 0 ≤ c
  slack : tol A.k b + Fintype.card J*(c*(5*t.a)+u) ≤ 1/2
  fee : exp (((2:ℝ)^A.k)^2*A.M)*(exp (-R)+Fintype.card J*e) ≤ exp (-A.d)/8

namespace Centre

variable (Z : Centre V J t T)

def base := (draw A.k T).prod Z.μ

def good (U : Block X A.k → Prop) (x : Block X A.k × V) := U x.1 ∧ safe Z.D x.1 x.2

def factor (W : Block X A.k → ℝ) (x : Block X A.k × V) :=
  W x.1 * full A.k Z.K x.1 x.2

theorem factor_nn (m : 0 ≤ A.M) (z : Bundle A.family A.d A.k T W) :
    ∀ x, 0 ≤ Z.factor W x :=
  fun x => mul_nonneg (z.bounds m x.1).1
    (prod_nonneg (fun i _ => (Z.suite.cap i (entry _ x.1 i) x.2).1))

theorem retained (m : 0 ≤ A.M) (z : Bundle A.family A.d A.k T W)
    (big : exp (-A.d)/2 < avg (draw A.k T) W U)
    (r : ∀ x, U x → Screen.low t.τ t.G t.B (5*t.a) A.k x) :
    exp (-A.d)/8 < Role.part Z.base (Z.factor W) (Z.good U) := by
  have g := marked_bundle Z.suite Z.pos Z.small Z.sharp Z.leaf m z big Z.marks Z.cn
    r Z.slack Z.fee
  rw [joint_eq] at g
  exact g

end Centre

#print axioms Centre.retained
end Bounds562.Star.Attach
