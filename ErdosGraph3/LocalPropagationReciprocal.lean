import ErdosGraph3.LocalPropagationExtend

/-!
# Monotonicity of a reciprocal correction

For each fixed q the difference p − 1/c(p,q) is nondecreasing
in p. The lower limit defining c poses no uniformity issue
because q and the starting order stay fixed during the transfer.
-/

noncomputable section
namespace Bounds667.Propagation
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

open Flags (Dense shrink)
variable {u v z C : ℝ}

lemma positive (a : 1 ≤ p) (e : 1 ≤ q) : 0 < c p q := by
  have j : 0 < (p:ℝ) := by exact_mod_cast a
  have h : 1/(p:ℝ) ≤ c p q := by
    simpa only [zero_add] using Flags.lower (t := 0) (q := q)
      (by simpa using (show 0 < q from e)) a
  exact (one_div_pos.mpr j).trans_le h

theorem reciprocal (a : 1 ≤ p) (e : 1 ≤ q) (d : ℕ) :
    1/c (p+d) q ≤ 1/c p q + d := by
  have s := positive a e
  have t := positive (show 1 ≤ p+d by omega) e
  by_contra! h
  obtain ⟨u,l,r⟩ := exists_between (show 1/c p q < 1/c (p+d) q - d by linarith only [h])
  have b := (one_div_pos.mpr s).trans l
  have j := (inverse (by positivity) t).mp (strict b ((inverse b s).mpr l) d)
  linarith only [j,r]

def saving (q p : ℕ) := (p:ℝ) - 1/c p q

theorem monotone (e : 1 ≤ q) : MonotoneOn (saving q) (Set.Ici 1) := by
  intro p a n _ w
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le w
  rw [saving,saving,Nat.cast_add]
  linarith only [reciprocal a e d]

#print axioms positive
#print axioms reciprocal
#print axioms monotone
end Bounds667.Propagation
