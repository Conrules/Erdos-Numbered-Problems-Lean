import ErdosGraph3.BipartiteStarOrientation
import ErdosGraph3.BipartiteStarEven
import ErdosGraph3.BipartiteStarOdd
import ErdosGraph3.BipartiteStarHandshake

/-!
# Erdős 558 for all multicolour stars

The case of a singleton part is solved for all positive
parameters. The general problem remains open.
For classical background see Chung and Graham (1975),
https://fanchung.ucsd.edu/mypaps/fanpap/5multicolor.pdf
-/

noncomputable section
namespace Bounds558.Star
open Finset SimpleGraph Real
open scoped Classical

open Moment (R forced ceiling)
variable {V I : Type} {n k s m t u d : ℕ}
  {C : Fin k → V → V → Prop}


theorem usual (a : 1 ≤ k) (t : ℕ) : R k 1 (t+1) ≤ k*t+2 := by
  have d := ceiling (Moment.first a 0 t)
  rw [show Moment.loss k 0 = 0 by simp [Moment.loss], add_zero,pow_one,mul_comm t k] at d
  exact d

/-- The classical multicolour star Ramsey number, in both orientations. -/
theorem erdos558_star (a : 1 ≤ k) (t : ℕ) :
    R k 1 (t+1) = (if Even k ∧ Odd t then k*t+1 else k*t+2) ∧
    R k (t+1) 1 = (if Even k ∧ Odd t then k*t+1 else k*t+2) := by
  rw [swap a (by omega : 1 ≤ t+1) le_rfl,and_self]
  split
  · next p =>
      have b : 1 ≤ t := by obtain ⟨_,e⟩ := p.2; omega
      exact le_antisymm (ceiling (parity a p.1 p.2)) (basic a b)
  next p =>
    refine le_antisymm (usual a t) ?_
    rcases Nat.even_or_odd t with h|h
    · exact evenDegree a h
    have o : Odd k := Nat.not_even_iff_odd.mp fun w => p ⟨w,h⟩
    exact oddProduct a (o.mul h)

theorem leastStar (a : 1 ≤ k) (t : ℕ) :
    IsLeast {m : ℕ | ∀ D : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i, completeBipartiteGraph (Fin 1) (Fin (t+1)) ⊑ D.labelGraph i}
      (if Even k ∧ Odd t then k*t+1 else k*t+2) := by
  rw [← (erdos558_star a t).1]
  exact Moment.least a le_rfl (by omega)

#print axioms usual
#print axioms erdos558_star
#print axioms leastStar
end Bounds558.Star
