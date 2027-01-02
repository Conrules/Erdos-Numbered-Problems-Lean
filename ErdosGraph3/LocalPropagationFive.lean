import ErdosGraph3.LocalPropagationSecond
import ErdosGraph3.LocalSphereTail

/-!
# A single equivalent condition at order five

At order five one power saving for K₂,₃ against a clique
is necessary and sufficient for all six comparisons. The proof
combines transfers between orders, the exact flag exponents,
and three unconditional high-density comparisons.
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

theorem five (i : c 5 4 < c 5 5) : Strict 5 := by
  have j : 1/2 < c 4 3 := by
    rw [Pair.place.1] at i
    exact i.trans_le Moore.five_four
  refine strictMonoOn_of_lt_succ Set.ordConnected_Icc ?_
  intro q _ b s
  have t : 1 ≤ q := b.1
  have z : q+1 ≤ 7 := s.2
  have w : q ≤ 6 := by omega
  interval_cases q
  · exact Flags.first_step (by decide)
  · exact inherits (by decide) (Square.middle_iff.mp j)
  · exact jump_mid (p := 3) (by decide)
  · exact i
  · exact (Sphere.divisor (p := 5) (t := 2) (by decide) (by decide)).2.2
  exact jump_last (p := 3) (by decide)

/-- The entire assertion at order five is equivalent to a single biclique saving. -/
theorem five_iff : Strict 5 ↔ Pair.Saving (Pair.R2 3) :=
  ⟨Pair.necessary,fun h => five (Pair.five_jump.mpr h)⟩

theorem chain (l : 5 ≤ n) (w : n ≤ 7) (h : Strict n) :
    Strict 5 ∧ Strict 4 ∧ ∀ p : ℕ, 4 ≤ p → c p 2 < c p 3 := by
  have t := five_iff.mpr (Moore.implies_biclique l w h)
  have a := Moore.implies159 (by omega) (by omega) h
  exact ⟨t,four_iff.mpr (Square.middle_iff.mpr a),all_second.mpr a⟩

#print axioms five
#print axioms five_iff
#print axioms chain
end Bounds667.Propagation
