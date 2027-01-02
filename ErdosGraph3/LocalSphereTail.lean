import ErdosGraph3.LocalSphereDivisor
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Arbitrarily long terminal runs of strict increases

For every prescribed m, every sufficiently large p such
that p−1 is divisible by m! has strict increases at all of
the final m steps. There are infinitely many such p.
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

theorem tail (l : 4 ≤ p) (d : ∀ t, 1 ≤ t → t ≤ m → t ∣ p-1) :
    1 ≤ before p m ∧ StrictMonoOn (c p) (Set.Icc (before p m) (endpoint p)) := by
  have f : m ≤ p-1 := by
    by_cases a : m = 0
    · omega
    exact Nat.le_of_dvd (by omega) (d m (by omega) le_rfl)
  have z := enough l
  have b : 1 ≤ before p m := by unfold before; omega
  refine ⟨b,strictMonoOn_of_lt_succ Set.ordConnected_Icc ?_⟩
  intro q _ u v
  have a : before p m ≤ q := u.1
  have w : q+1 ≤ endpoint p := v.2
  unfold before at a
  obtain ⟨_,_,r⟩ := divisor l (d (endpoint p - q) (by omega) (by omega))
  rw [show before p (endpoint p - q) = q by unfold before;omega] at r
  exact r

theorem factorial (l : 4 ≤ p) (d : m.factorial ∣ p-1) :
    1 ≤ before p m ∧ StrictMonoOn (c p) (Set.Icc (before p m) (endpoint p)) :=
  tail l fun _ u v => dvd_trans (Nat.dvd_factorial u v) d

theorem long_runs (m N : ℕ) :
    ∃ p ≥ N, 4 ≤ p ∧ 1 ≤ before p m ∧ before p m + m = endpoint p ∧
      StrictMonoOn (c p) (Set.Icc (before p m) (endpoint p)) := by
  let p := m.factorial * (N+3) + 1
  have i := Nat.le_mul_of_pos_left (N+3) (Nat.factorial_pos m)
  have b : 4 ≤ p := by unfold p;omega
  have w : m.factorial ∣ p-1 := by
    unfold p
    rw [Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  obtain ⟨u,v⟩ := factorial b w
  refine ⟨p,by unfold p;omega,b,u,?_,v⟩
  unfold before at u ⊢
  omega

theorem infinitely_many (m : ℕ) :
    Set.Infinite {p : ℕ | 4 ≤ p ∧ 1 ≤ before p m ∧ before p m + m = endpoint p ∧
      StrictMonoOn (c p) (Set.Icc (before p m) (endpoint p))} := by
  intro f
  obtain ⟨N,h⟩ := f.bddAbove
  obtain ⟨p,v,w⟩ := long_runs m (N+1)
  exact (not_le_of_gt v) (h (show p ∈ _ from w))

#print axioms tail
#print axioms factorial
#print axioms long_runs
#print axioms infinitely_many
end Bounds667.Sphere
