import ErdosGraph3.SplitAttachTwo
import ErdosGraph3.SplitAttachReceiver

/-!
# A receiving centre with one future and no outside tags

We construct the joint attachment data from rectangle estimates
on the incoming laws. No upper tests for a whole list or for
forbidden events are assumed. All distinct ordered pairs can be
marked at once.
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

variable {b L δ H R : ℝ} {D : X → X → X → Prop}

abbrev Marks (k : ℕ) := {u : idx k × idx k // u.1 ≠ u.2}

def flag (k : ℕ) (D : X → X → X → Prop) (j : Marks k) (x : Block X k) (v : X) :=
  D (entry k x j.val.1) (entry k x j.val.2) v

def scale (k : ℕ) (δ : ℝ) := exp (((2:ℝ)^k)*δ)

def err (k : ℕ) (L H : ℝ) := (2:ℝ)^k * exp (((2:ℝ)^k)*L-H)

theorem flags (p : 0 ≤ δ) (l : δ ≤ t.L)
    (r : ∀ i, Rectangle t.τ (entry A.k T i) t.G (1+δ) (exp (-H)))
    (w : ∀ x y v, ind (D x y v) ≤ t.B x y v) :
    Marked t.τ T (fun _ => t.G) (flag A.k D) t.τ t.G t.B
      (scale A.k δ) 0 (err A.k t.L H) := by
  intro j
  have f := two j.property p l (fun x y => ⟨t.there.pos x y,t.upper x y⟩)
    r D t.B w (idx_size A.k)
  push_cast at f
  exact ⟨_,_,j.property,f.pull⟩

structure Budget (t : Receiver A σ E) (δ H b R : ℝ) : Prop where
  pn : 0 ≤ δ
  logcap : δ ≤ t.L
  pos : 0 < b
  small : b ≤ 1
  grow : 4*((2:ℝ)^A.k+1)*δ ≤ b
  sharp : price (tune (2^A.k)) (2^A.k) t.L b R + overhead (2^A.k) t.L ≤ H
  slack : tol A.k b + Fintype.card (Marks A.k)*(scale A.k δ*(5*t.a)) ≤ 1/2
  fee : exp (((2:ℝ)^A.k)^2*A.M)*(exp (-R) + Fintype.card (Marks A.k) *
    err A.k t.L H) ≤ exp (-A.d)/8

def Budget.centre (y : Budget t δ H b R)
    (r : ∀ i, Rectangle t.τ (entry A.k T i) t.G (1+δ) (exp (-H)))
    (w : ∀ x z v, ind (D x z v) ≤ t.B x z v) : Centre X (Marks A.k) t T where
  μ := t.τ
  K _ := t.G
  D := flag A.k D
  L := t.L
  H := price (tune (2^A.k)) (2^A.k) t.L b R
  b := b
  R := R
  c := scale A.k δ
  u := 0
  e := err A.k t.L H
  suite := of_rectangles _ _ _ (idx_size A.k) y.pos y.small y.pn y.logcap
    (by push_cast; exact y.grow) (fun _ x v => ⟨t.there.pos x v,t.upper x v⟩) r y.sharp
  pos := y.pos
  small := y.small
  sharp := le_rfl
  leaf := fun _ x _ => by
    change 1 - b ≤ mean t.τ (t.G x)
    rw [t.there.row]
    exact sub_le_self _ y.pos.le
  marks := flags y.pn y.logcap r w
  cn := (exp_pos _).le
  slack := by rw [add_zero]; exact y.slack
  fee := y.fee

#print axioms flags
#print axioms Budget.centre
end Bounds562.Star.Attach
