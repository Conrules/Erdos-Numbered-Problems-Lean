import ErdosGraph3.RadoTwoParts
import ErdosGraph3.RadoTournament
import Mathlib.Tactic.FieldSimp

/-!
# A single step of the tournament recursion

Suppose the size of a set avoiding an independent (k+1)-set and a
transitive m-tournament is at most P, and the degree is at most D.
A neighbourhood one level up has two parts to which these bounds
apply. The coefficient for their cross edges is zero in the
definition of D. Set t = 1 / ((1+D)L).
-/

noncomputable section
namespace Bounds112.Avoid
open Finset HardCore Real
open scoped Classical
variable {V : Type} {G : V → V → Prop} {S : Finset V} {k m : ℕ}
  {D L P s y : ℝ}

theorem step (h : Avoid G k (m+1) S)
    (bound : ∀ R, Avoid G k m R → (#R : ℝ) ≤ P ∧ Sparse G R D)
    (hp : 0 ≤ P) (hd : 0 ≤ D) (hl : 1 ≤ L) (hy : 1 ≤ y)
    (hs : 3 ≤ s) (ls : 2 + log s ≤ s) :
    (1+log y)*((#S : ℝ)-k) ≤ k * (y*L*(1+D) + s*(1+2/L)*P) := by
  have deg := h.degree_bound (fun R a => (bound R a).1)
  let t := 1 / ((1+D)*L)
  have pl : 0 < L := by linarith
  have py : 0 < y := by linarith
  have ps : 0 < s := by linarith
  have ly := log_nonneg hy
  have ht : 0 < t := by unfold t; positivity
  have hu : (1+D)*t = 1/L := by
    unfold t
    field_simp
  have u : 1/L ≤ 1 := (div_le_iff₀ pl).mpr (by linarith)
  have b : 0 ≤ s*(1+2*(1/L))/2 := by positivity
  have a : 0 ≤ 1+log y+y/t+2*P*(s*(1+2*(1/L))/2) := by positivity
  have o := deg.order (c := 1+log y) ht b a h.cap (by
    intro x hx R r
    obtain ⟨A,B,e,d,ar,br⟩ := h.split hx r
    rw [← e]
    exact sparse_test (bound A ar).2 (bound B br).2 d hd ht hu u hs ls py)
  have v : y/t = y*L*(1+D) := by
    unfold t
    field_simp
  rw [v,show 2*(1/L) = 2/L by ring] at o
  linarith only [o]

#print axioms step
end Bounds112.Avoid
