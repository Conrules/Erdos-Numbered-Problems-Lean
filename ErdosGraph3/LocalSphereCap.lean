import ErdosGraph3.LocalSphereJoin

/-!
# Extending a small dense set to the tested order

A minimum degree assumption allows padding by one vertex and
at least one edge at every step. Thus a local cap at exactly
p vertices controls smaller nonempty sets with the same excess.
-/

noncomputable section
namespace Bounds667.Sphere
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Growth (Floor increase)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u v w : V} {n N m k p q r t a b d i j h K : ℕ}

lemma smaller {A : Finset V} (g : Limit G p r) (f : Floor G S p) (s : A ⊆ S)
    (u : A.Nonempty) (l : #A ≤ p) : #(edges G A) + p ≤ #A + r := by
  by_cases a : #A = p
  · have w := g A a
    omega
  obtain ⟨y,v,t,x,b,e⟩ := f.outside s u (by omega)
  have w := increase b t e
  have q := smaller g f (A := insert y A) (insert_subset v s)
    (insert_nonempty _ _) (by rw [card_insert_of_notMem t];omega)
  rw [card_insert_of_notMem t] at q
  omega
termination_by p - #A
decreasing_by rw [card_insert_of_notMem t]; omega

theorem reject (g : Limit G p r) (f : Floor G S p) (l : r+3 ≤ p+k)
    (s : A ⊆ S) (a : Enough G A) (b : z ∈ S) (c : z ∉ A) (v : #A+1 ≤ p)
    (m : k ≤ deg G (insert z A) z) : False := by
  have q := smaller g f (insert_subset b s) (insert_nonempty z A)
    (by rw [card_insert_of_notMem c]; exact v)
  have t := remove G (mem_insert_self z A)
  rw [erase_insert c] at t
  rw [card_insert_of_notMem c] at q
  unfold Enough at a
  omega

/-- The layer calculation uses k contacts besides the predecessor. -/
structure Fit (p r k h : ℕ) : Prop where
  pos : 1 ≤ k
  cost : (k+1)*h + 1 ≤ p
  cap : r + 2 ≤ p + k

lemma Fit.earlier (a : Fit p r k h) (b : i ≤ h) : Fit p r k i :=
  ⟨a.pos, le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ b) _) a.cost, a.cap⟩

#print axioms smaller
#print axioms reject
end Bounds667.Sphere
