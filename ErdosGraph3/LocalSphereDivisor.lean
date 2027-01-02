import ErdosGraph3.LocalSphereStrict

/-!
# A strict increase for each divisor of p−1

For p at least four, let E = choose(p−1,2)+1. The exponent
increases strictly from E−t to E−t+1 for every positive
divisor t of p−1. The divisor one gives the last step.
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

def endpoint (p : ℕ) := (p-1).choose 2 + 1

def before (p t : ℕ) := endpoint p - t

lemma pairs (u : 1 ≤ p) : p.choose 2 = (p-1).choose 2 + (p-1) := by
  cases p with
  | zero => omega
  | succ p => rw [Nat.choose_succ_succ p 1,Nat.choose_one_right,add_comm,Nat.succ_sub_one]

lemma enough (l : 4 ≤ p) : p ≤ endpoint p := by
  have t := pairs (show 1 ≤ p-1 by omega)
  have a := Nat.choose_pos (show 2 ≤ p-1-1 by omega)
  unfold endpoint
  omega

lemma top_jump (l : 4 ≤ p) : c p (before p 1) < c p (before p 1 + 1) := by
  obtain ⟨n,v⟩ := Nat.exists_eq_add_of_le (show 2 ≤ p by omega)
  have a : p = n+2 := by omega
  rw [a,before,endpoint,show n+2-1=n+1 by omega,Nat.add_sub_cancel]
  exact jump_last (by omega)

theorem divisor (l : 4 ≤ p) (d : t ∣ p-1) :
    1 ≤ before p t ∧ before p t < endpoint p ∧
      c p (before p t) < c p (before p t+1) := by
  have b := Nat.pos_of_dvd_of_pos d (show 0 < p-1 by omega)
  have f := Nat.le_of_dvd (show 0 < p-1 by omega) d
  have z := enough l
  refine ⟨by unfold before; omega,by unfold before;omega,?_⟩
  by_cases a : t = 1
  · subst t;exact top_jump l
  obtain ⟨h,w⟩ := d
  have j : 1 ≤ h := by
    by_contra! q
    rw [show h=0 by omega,mul_zero] at w
    omega
  refine jump (r := p+t-3) (t := t) (by omega) j (by omega) (by omega) ?_
  rw [pairs (by omega : 1 ≤ p),before,endpoint]
  unfold endpoint at z
  omega

#print axioms enough
#print axioms top_jump
#print axioms divisor
end Bounds667.Sphere
