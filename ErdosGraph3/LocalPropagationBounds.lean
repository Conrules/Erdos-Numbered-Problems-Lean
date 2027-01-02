import ErdosGraph3.LocalPropagationSecond

/-!
# Bounds on the reciprocal correction

The triangular threshold gives a lower bound t while
the elementary flag dimension p−q gives the upper bound q.
Stronger edge conditions also increase the correction weakly.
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

lemma cap (a : 1 ≤ p) (e : 1 ≤ q) : saving q p ≤ q := by
  have h := one_div_pos.mpr (positive a e)
  rcases le_or_gt p q with b|b
  · unfold saving
    linarith only [h,show (p:ℝ) ≤ q by exact_mod_cast b]
  have k := Flags.upper (Flags.fit_add (p-q) q) (show 1 ≤ p-q by omega)
  rw [Nat.sub_add_cancel b.le,Nat.cast_sub b.le] at k
  have t := one_div_le_one_div_of_le (positive a e) k
  rw [one_div_one_div] at t
  unfold saving
  linarith only [t]

lemma floor (h : t.choose 2 < q) (l : t < p) : (t:ℝ) ≤ saving q p := by
  have w := Flags.lower h (show 1 ≤ p-t by omega)
  rw [Nat.add_sub_of_le l.le,Nat.cast_sub l.le] at w
  have b : (t:ℝ) < p := by exact_mod_cast l
  have v := one_div_le_one_div_of_le (one_div_pos.mpr (sub_pos.mpr b)) w
  rw [one_div_one_div] at v
  unfold saving
  linarith only [v]

lemma H_mono (w : q ≤ r) (p n : ℕ) : H p q n ≤ H p r n := by
  rcases lt_or_ge (H p r n) n with v|v
  · obtain ⟨G,g,h⟩ := H_witness v
    exact H_upper (fun T i => w.trans (g T i)) h
  exact (H_le p q n).trans v

theorem order (a : 1 ≤ p) (e : 1 ≤ q) (h : q ≤ r) : saving q p ≤ saving r p := by
  have b : c p q ≤ c p r := Moore.compare (H_mono h p)
  exact sub_le_sub_left (one_div_le_one_div_of_le (positive a e) b) _

#print axioms cap
#print axioms floor
#print axioms H_mono
#print axioms order
end Bounds667.Propagation
