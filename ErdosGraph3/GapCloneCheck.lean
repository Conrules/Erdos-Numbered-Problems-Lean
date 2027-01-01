import ErdosGraph3.GapCloneGraph

/-!
# Checking the two clique bounds

Apply the red and blue counting lemmas to the three parts
of each clique. The projection is needed only in red, and
the saturation argument only in blue.
-/

noncomputable section
namespace RamseyGaps.Clone
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {k m n a b : ℕ}
  {z : Fin k ↪ V} {A : Finset V} {X Y : Finset (Fin k)}

variable [Fintype V]

theorem expand_red (p : 4 ≤ k) (r : Root G z) (g : Limited G univ k) :
    Limited (expand G z) univ k := by
  intro T _ h
  rw [←length T]
  refine red z ?_ (inside p ?_) ?_ (disjoint_left.mpr ?_)
  · refine project ?_ r ?_ (g.restrict (subset_univ _))
    · intro _ i _ j d
      exact h (old i) (old j) (by simpa using d)
    intro _ i _ j
    exact h (old i) (copy j) (by simp)
  · intro i a j b
    by_cases d : i = j
    · rw [d]
    have v : i ≠ j ∧ part i = part j := h (copy a) (copy b) (by simpa using d)
    exact v.2
  · intro _ i _ j
    exact h (old i) (fresh j) (by simp)
  intro i a b
  exact (h (copy a) (fresh b) (by simp) : i ≠ i) rfl

theorem expand_blue (r : Root G z) (g : Limited Gᶜ univ m) :
    Limited (expand G z)ᶜ univ (m+1) := by
  intro T _ h
  rw [←length T]
  refine blue g r ?_ (across ?_) (card_le_one.mpr ?_) ?_ ?_ ?_
  · intro _ i _ j d
    exact ⟨d,(h (old i) (old j) (by simpa using d)).2⟩
  · intro _ i _ j d e
    exact (h (copy i) (copy j) (by simpa using d)).2 ⟨d,e⟩
  · intro _ i _ j
    exact Classical.byContradiction fun d => (h (fresh i) (fresh j) (by simpa using d)).2 d
  · intro _ i _ j
    exact (h (old i) (copy j) (by simp)).2
  · intro _ i _ j
    exact (h (old i) (fresh j) (by simp)).2
  intro _ i _ j
  exact Classical.byContradiction ((h (copy i) (fresh j) (by simp)).2)

theorem expand_safe (p : 4 ≤ k) (r : Root G z) (g : Avoid G univ k m) :
    Avoid (expand G z) univ k (m+1) := ⟨expand_red p r g.1,expand_blue r g.2⟩

#print axioms expand_red
#print axioms expand_blue
#print axioms expand_safe
end RamseyGaps.Clone
