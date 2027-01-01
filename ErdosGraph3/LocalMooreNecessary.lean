import ErdosGraph3.LocalMooreTransfer

/-!
# Eleven instances of Erdős 667 that each imply Erdős 159

For each fixed test order from 4 through 14, the first step
after reaching exponent one half would imply Erdős 159. If
that power saving fails, we obtain eleven explicit equalities.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

theorem step (w : 2 ≤ p) (h : Strict (p+2)) :
    1/2 < c (p+2) (p.choose 2+2) := by
  rw [← exact_mid (show 1 ≤ p by omega)]
  unfold Strict at h
  rw [show p+2-1=p+1 by omega] at h
  have a : (p+1).choose 2 = p.choose 2+p := by
    rw [Nat.choose_succ_succ p 1,Nat.choose_one_right,add_comm]
  exact h (Set.mem_Icc.mpr ⟨by omega,by omega⟩)
    (Set.mem_Icc.mpr ⟨by omega,by omega⟩) (by omega)

theorem implies159 (l : 4 ≤ n) (u : n ≤ 14) (h : Strict n) : Square.PowerSaving := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  rw [add_comm] at l u h
  apply Square.middle_iff.mp
  exact (step (by omega) h).trans_le (upper_four (by omega) (by omega))

theorem simultaneous_failure (h : ¬ Square.PowerSaving) (l : 2 ≤ p) (u : p ≤ 12) :
    c (p+2) (p.choose 2+1) = c (p+2) (p.choose 2+2) := by
  have w : c 4 3 ≤ 1/2 := le_of_not_gt (mt Square.middle_iff.mp h)
  rw [exact_mid (by omega : 1 ≤ p)]
  exact le_antisymm (square_root (by omega) (count l)) ((upper_four l u).trans w)
#print axioms step
#print axioms implies159
#print axioms simultaneous_failure
end Bounds667.Moore
