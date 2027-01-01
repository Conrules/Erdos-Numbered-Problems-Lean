import ErdosGraph3.LocalDensityWitness
import ErdosGraph3.GapOrderBound

/-!
# A two-parameter local lemma bound for Erdős 667

The short constraints involve r+1 edges and the long constraints
involve all pairs on k vertices. Apply the weighted counting
lemma from the off-diagonal Ramsey bound.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

open RamseyGaps.Local RamseyGaps.Biased
variable {w : ℝ}

theorem criterion (e : r+q = p.choose 2) (l : 2 ≤ k) (a : 0 ≤ w)
    (u : 4*((N-2).choose (p-2):ℝ)*((p.choose 2).choose (r+1):ℝ) ≤ (w+1/2)^r)
    (v : 4*((N-2).choose (k-2):ℝ)*w^(k.choose 2) ≤ (w+1/2)^(k.choose 2-1)) :
    H p q N < k := by
  obtain ⟨c,g⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.choose_pos l).ne'
  rw [g,Nat.succ_sub_one] at v
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let P : Finset (Fin N) := univ
  have j := system P p r
  have h := system_of_cliques P g
  have z : #P = N := by simp [P]
  rw [z] at j h
  rw [mul_assoc,← Nat.cast_mul] at u
  obtain ⟨F,i⟩ := colourable j h a u v (P.powersetCard 2)
  exact Nat.lt_succ_of_le (witness e i)
#print axioms criterion
end Bounds667
