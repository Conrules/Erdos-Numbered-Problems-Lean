import ErdosGraph3.LocalMooreAverage

/-!
# Simultaneous comparisons at orders four through seven

Strictness at order six or seven also implies a power saving
for the Ramsey number of a biclique with parts of size two and
three versus a clique.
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

theorem five_four : c 5 5 ≤ c 4 3 :=
  upper_next (p := 4) (r := 3) (t := 5) (by decide) (by decide) (by decide) (by decide)

theorem six_five : c 6 8 ≤ c 5 5 :=
  upper_next (p := 5) (r := 5) (t := 7) (by decide) (by decide) (by decide) (by decide)

theorem seven_six : c 7 12 ≤ c 6 8 :=
  upper_next (p := 6) (r := 7) (t := 9) (by decide) (by decide) (by decide) (by decide)

theorem ordered :
    1/2 ≤ c 7 12 ∧ c 7 12 ≤ c 6 8 ∧ c 6 8 ≤ c 5 5 ∧ c 5 5 ≤ c 4 3 :=
  ⟨square_root (p := 5) (r := 9) (by decide) (by decide),seven_six,six_five,five_four⟩

theorem implies_biclique (l : 5 ≤ n) (u : n ≤ 7) (h : Strict n) :
    Pair.Saving (Pair.R2 3) := by
  obtain rfl|rfl|rfl : n = 5 ∨ n = 6 ∨ n = 7 := by omega
  · exact Pair.necessary h
  · exact Pair.relation.saving.mp ((step (p := 4) (by decide) h).trans_le six_five)
  exact Pair.relation.saving.mp ((step (p := 5) (by decide) h).trans_le
    (seven_six.trans six_five))

theorem six_seven_flat (h : ¬ Pair.Saving (Pair.R2 3)) :
    c 5 5 = 1/2 ∧ c 6 8 = 1/2 ∧ c 7 12 = 1/2 := by
  have a : c 5 5 ≤ 1/2 := le_of_not_gt (mt Pair.relation.saving.mp h)
  exact ⟨le_antisymm a Pair.place.2.1,le_antisymm (six_five.trans a)
    (ordered.1.trans seven_six),le_antisymm (seven_six.trans (six_five.trans a)) ordered.1⟩
#print axioms five_four
#print axioms six_five
#print axioms seven_six
#print axioms ordered
#print axioms implies_biclique
#print axioms six_seven_flat
end Bounds667.Moore
