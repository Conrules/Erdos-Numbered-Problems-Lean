import ErdosGraph3.CrownBalance

/-!
# The matching of missing edges is an involution

An oriented edge can be encoded by two distinct rows.
We can send one such pair to any other by permuting just
the rows. The corresponding permutation on columns will
be determined by the matching.
-/

noncomputable section
namespace Bounds766.Crown
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {n k l a d : ℕ} {H J K : SimpleGraph (Fin k)} {A : Finset (Fin k)}
  {x y z u v w i j : Fin k}

def Near.mate (h : Near H A) (x : Fin k) : Fin k :=
  (h.missing_unique x).exists.choose

lemma Near.mate_spec (h : Near H A) (x : Fin k) :
    (across A).Adj x (h.mate x) ∧ ¬ H.Adj x (h.mate x) :=
  (h.missing_unique x).exists.choose_spec

lemma Near.involutive (h : Near H A) : Function.Involutive h.mate := by
  intro x
  have s := h.mate_spec x
  exact (h.missing_unique (h.mate x)).unique (h.mate_spec _)
    ⟨s.1.symm,fun q => s.2 q.symm⟩

lemma Near.side (h : Near H A) (x : Fin k) : h.mate x ∈ A ↔ x ∉ A := by
  have p := (h.mate_spec x).1
  change x ∈ A ∧ h.mate x ∉ A ∨ x ∉ A ∧ h.mate x ∈ A at p
  tauto

lemma Near.link (h : Near H A) (u : x ∈ A) (v : y ∉ A) :
    H.Adj x y ↔ x ≠ h.mate y := by
  constructor
  · intro xy e
    subst x
    exact (h.mate_spec y).2 xy.symm
  intro q
  by_contra bad
  exact q ((h.missing_unique y).unique ⟨.inr ⟨v,u⟩,fun e => bad e.symm⟩ (h.mate_spec y))

lemma two_rows (u : x ∈ A) (v : y ∈ A) (a : i ∈ A) (b : j ∈ A)
    (s : x ≠ y) (t : i ≠ j) :
    ∃ p : Equiv.Perm (Fin k), p x = i ∧ p y = j ∧ ∀ z, p z ∈ A ↔ z ∈ A := by
  let p := Equiv.swap x i
  have f (z) : p z ∈ A ↔ z ∈ A := swap_part (by simp [u,a]) _
  have e : i ≠ p y := by simpa [p] using p.injective.ne s
  have m : p y ∈ A := (f y).mpr v
  refine ⟨p.trans (Equiv.swap (p y) j),?_,?_,fun z => ?_⟩
  · rw [Equiv.trans_apply,show p x = i from Equiv.swap_apply_left x i,
      Equiv.swap_apply_of_ne_of_ne e t]
  · rw [Equiv.trans_apply,Equiv.swap_apply_left]
  rw [Equiv.trans_apply,swap_part (show p y ∈ A ↔ j ∈ A by simp [m,b]),f]

#print axioms Near.involutive
#print axioms Near.link
#print axioms two_rows
end Bounds766.Crown
