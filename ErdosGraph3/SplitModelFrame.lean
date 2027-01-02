import ErdosGraph3.SplitModelFlags

/-!
# A local sufficient condition for simultaneous insertion

One expansion on two lists supplies both sorts of masked tests.
The remaining hypotheses are one-leaf lower bounds, pointwise
caps, marks on individual triples, and numerical inequalities.
Existence of such data for an arbitrary trial is not asserted.
-/

noncomputable section
namespace Bounds562.Star.Model
open Finset SimpleGraph Real
open scoped Classical

open Split Delete Attach

variable {I X V Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype V] [Fintype Y]
  {μ ν : Law V} {σ : Law X} {F : X → V → ℝ} {c p q e b η ε L H u R : ℝ}
  {S : I → Law Y} {Z O : Finset I} {W : V → ℝ} {P : X → Prop}

open Copies Trial

variable {A : Request X} {E : SimpleGraph X} {t : Receiver A σ E}
  {T : Laws X A.k} {K : idx A.k → X → V → ℝ}
  {F₀ : ((idx A.k → X) × (idx A.k → X)) → V → ℝ}
  {M : Expansion I Y ((productLaw (entry A.k T)).prod (productLaw (entry A.k T))) μ F₀}
  {J : Type} [Fintype J] {D : J → Block X A.k → V → Prop}

structure Frame (I Y V J : Type) [Fintype I] [DecidableEq I] [Fintype Y] [Fintype V]
    [Fintype J] (t : Receiver A σ E) (T : Laws X A.k) where
  μ : Law V
  K : idx A.k → X → V → ℝ
  D : J → Block X A.k → V → Prop
  F : ((idx A.k → X) × (idx A.k → X)) → V → ℝ
  M : Expansion I Y ((productLaw (entry A.k T)).prod (productLaw (entry A.k T))) μ F
  s : Slots M K
  marks : ∀ j, Location s t (D j)
  L : ℝ
  H : ℝ
  b : ℝ
  R : ℝ
  c : ℝ
  u : ℝ
  e : ℝ
  logcap : 0 ≤ L
  cap : ∀ i x v, K i x v ≤ exp L
  leaf : ready μ A.k K b T
  level : Precision M b H
  upper : Limits M c u e
  pos : 0 < b
  small : b ≤ 1
  sharp : price (tune (2^A.k)) (2^A.k) L b R ≤ H
  cn : 0 ≤ c
  slack : Attach.tol A.k b + Fintype.card J*(c*(5*t.a)+u) ≤ 1/2
  fee : exp (((2:ℝ)^A.k)^2*A.M)*(exp (-R)+Fintype.card J*e) ≤ exp (-A.d)/8

def Frame.centre (q : Frame I Y V J t T) : Centre V J t T where
  μ := q.μ
  K := q.K
  D := q.D
  L := q.L
  H := q.H
  b := q.b
  R := q.R
  c := q.c
  u := q.u
  e := q.e
  suite := q.s.suite (idx_size A.k) q.logcap q.cap q.level
  pos := q.pos
  small := q.small
  sharp := q.sharp
  leaf := q.leaf
  marks := flags q.s q.upper q.marks
  cn := q.cn
  slack := q.slack
  fee := q.fee

theorem insert_from_local {ζ : Law X} (m : 0 ≤ A.M) (v : Dom 1 ζ σ)
    (p : Screen.passes ζ t.screen) (w : ¬ Rare A.family A.colour ζ A.r A.d A.k E)
    (f : ∀ T : Laws X A.k, Fits (A.r+2) t.ρ A.k T → Screen.OnScreen T t.S →
      Nonempty (Frame I Y V J t T)) :
    ∃ T : Laws X A.k, Fits (A.r+2) t.ρ A.k T ∧ Screen.OnScreen T t.S ∧
      ∃ W : Block X A.k → ℝ, Bundle A.family A.d A.k T W ∧
        ∃ q : Frame I Y V J t T, ∃ ρ, Installed q.centre W ρ := by
  obtain ⟨T,s,h,W,z,j⟩ := place V J m (t.insert m v p w)
  obtain ⟨q⟩ := f T s h
  exact ⟨T,s,h,W,z,q,j q.centre⟩

#print axioms Frame.centre
#print axioms insert_from_local
end Bounds562.Star.Model
