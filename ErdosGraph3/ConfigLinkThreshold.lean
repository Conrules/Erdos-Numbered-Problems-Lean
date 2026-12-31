import ErdosGraph3.ConfigLinkHybrid

/-!
# Equivalence at each fixed edge count

For each s separately, the triple case of Erdős 1178 is
equivalent to every sparse threshold at exponent t in the
Brown–Erdős–Sós variant of Erdős 1157. No unproved instance
of either conjecture is used.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

open scoped ENat

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


theorem threshold_iff (p : 0 < s) :
    threshold r t s ≤ (v : ℕ∞) ↔ Vanishes r v s t := by
  refine ⟨?_,at_most⟩
  intro l
  by_contra! z
  have w : (↑(v+1 : ℕ) : ℕ∞) ≤ threshold r t s := by
    refine le_iInf fun k => le_iInf fun q => ?_
    suffices v+1 ≤ k by exact_mod_cast this
    by_contra! d
    have x := lift_o p (by omega : k+0 ≤ v) q
    exact z (by simpa only [Nat.add_zero] using x)
  exact (show (v:ℕ∞) < ↑(v+1 : ℕ) by exact_mod_cast Nat.lt_succ_self v).not_ge (w.trans l)

theorem lower_uniformity (p : 2 ≤ u) (q : u ≤ v) (d : ℕ)
    (w : Vanishes u v s t) : Vanishes (d+u) (d*s+v) s t := by
  apply vanishes_iff.mpr
  intro ε x
  filter_upwards [vanishes_iff.mp w x,eventually_ge_atTop (d*s+v)] with n i j
  exact (Nat.cast_le.mpr (lossless p q j)).trans i

theorem from_triples (a : 2 ≤ t) (b : t < r) (p : 0 < s)
    (j : (r-t)*s+t+d ≤ k) (w : Vanishes 3 (s+2+d) s 2) : Vanishes r k s t := by
  obtain ⟨z,c⟩ := triple_parameters a b s d
  have h := lower_uniformity (by decide : 2 ≤ 3) (by omega : 3 ≤ s+2+d) (r-t-1) w
  have x := lift_o p (c.le.trans j) h
  rwa [z,Nat.add_sub_of_le a] at x

theorem reduction (p : 3 ≤ s) :
    threshold 3 2 s = (↑(s+3 : ℕ):ℕ∞) ↔
      ∀ r t : ℕ, 2 ≤ t → t < r →
        threshold r t s = (↑((r-t)*s+t+1 : ℕ):ℕ∞) := by
  constructor
  · intro x r t a b
    have w := (threshold_iff (by omega : 0 < s)).mp x.le
    refine le_antisymm (at_most ?_) (lower (by omega) b.le)
    exact from_triples a b (by omega) (d := 1) le_rfl w
  · intro x
    simpa only [show 3-2 = (1:ℕ) by decide,one_mul,Nat.add_assoc] using
      x 3 2 (by decide) (by decide)

#print axioms threshold_iff
#print axioms lower_uniformity
#print axioms from_triples
#print axioms reduction
end Bounds1157.Links
