import ErdosGraph3.CrownMate

/-!
# Edge transitivity of the crown graph

Conjugate the row permutation by the matching on the
other shore. The result preserves adjacency and sends
the specified oriented edge to the target edge.
-/

noncomputable section
namespace Bounds766.Crown
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {n k l a d : ℕ} {H J K : SimpleGraph (Fin k)} {A : Finset (Fin k)}
  {x y z u v w i j : Fin k}

def Near.act (h : Near H A) (p : Equiv.Perm (Fin k)) (x : Fin k) :=
  if x ∈ A then p x else h.mate (p (h.mate x))

lemma Near.act_side (h : Near H A) {p : Equiv.Perm (Fin k)}
    (s : ∀ z, p z ∈ A ↔ z ∈ A) (x : Fin k) :
    h.act p x ∈ A ↔ x ∈ A := by
  by_cases m : x ∈ A <;> simp [act,m,s,h.side]

lemma Near.act_inj (h : Near H A) {p : Equiv.Perm (Fin k)}
    (s : ∀ z, p z ∈ A ↔ z ∈ A) : Function.Injective (h.act p) := by
  intro x y e
  have m : x ∈ A ↔ y ∈ A := by rw [← h.act_side s x,← h.act_side s y,e]
  by_cases u : x ∈ A
  · rw [act,act,if_pos u,if_pos (m.mp u)] at e
    exact p.injective e
  rw [act,act,if_neg u,if_neg (mt m.mpr u)] at e
  exact h.involutive.injective (p.injective (h.involutive.injective e))

lemma Near.act_edge (h : Near H A) {p : Equiv.Perm (Fin k)}
    (s : ∀ z, p z ∈ A ↔ z ∈ A) (a : H.Adj x y) :
    H.Adj (h.act p x) (h.act p y) := by
  have step {i j} (u : i ∈ A) (v : j ∉ A) (e : H.Adj i j) :
      H.Adj (h.act p i) (h.act p j) := by
    rw [h.link ((h.act_side s i).mpr u) (mt (h.act_side s j).mp v),act,act,
      if_pos u,if_neg v,h.involutive _]
    exact p.injective.ne ((h.link u v).mp e)
  rcases h.sub a with r|r
  · exact step r.1 r.2 a
  exact (step r.2 r.1 a.symm).symm

theorem Near.motion (h : Near H A)
    (u : x ∈ A) (v : y ∉ A) (a : H.Adj x y)
    (r : i ∈ A) (t : j ∉ A) (b : H.Adj i j) :
    ∃ f : Fin k ↪ Fin k, f x = i ∧ f y = j ∧ H ≤ H.comap f := by
  obtain ⟨p,px,py,s⟩ := two_rows u ((h.side y).mpr v) r ((h.side j).mpr t)
    ((h.link u v).mp a) ((h.link r t).mp b)
  refine ⟨⟨_,h.act_inj s⟩,?_,?_,fun _ _ => h.act_edge s⟩
  · change h.act p x = i
    rw [act,if_pos u,px]
  change h.act p y = j
  rw [act,if_neg v,py,h.involutive _]

#print axioms Near.act_inj
#print axioms Near.act_edge
#print axioms Near.motion
end Bounds766.Crown
