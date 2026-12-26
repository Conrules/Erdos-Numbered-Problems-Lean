import ErdosGraph3.RadoBatch16
import ErdosGraph3.RadoDigraph
import ErdosGraph3.RadoSmall
import ErdosGraph3.K9
import ErdosGraph3.K10
import ErdosGraph3.K11
import ErdosGraph3.K12
import ErdosGraph3.K13
import ErdosGraph3.K14

/-!
# Small orders and finite intervals for Erdős 112

The exact values at n = 2,3,4,5 are classical. This proof of the
upper bounds uses a single table, with no classification of extremal
graphs. The inequalities at n >= 6 are partial results. For comparison,
see the stronger announced k(6,3) <= 31 at
github.com/MOAI-cloud/Digraph-Ramsey-number and the conditional
k(7,3) <= 43, k(8,3) <= 57, k(9,3) <= 73 in aiXiv:2612.07693.
The bounds below use neither external computation.
-/

namespace Bounds112
open Bounds112.Finite

theorem finite_upper {j : ℕ} (hj : j ≤ 16) :
    directed (j+1) 3 ≤ data.width j + 1 := by
  rw [directed_three]
  exact checked16.upper hj

theorem exact1 : directed 1 3 = 1 := by
  apply le_antisymm ((finite_upper (j := 0) (by decide)).trans (by decide +kernel))
  rw [directed_three]
  have h := threshold 1 (fun _ _ => False)
  rcases h with ⟨s,b,_⟩|⟨_,_,_,_,_,_,e,_⟩
  · have m := s.card_le_univ
    rw [Fintype.card_fin] at m
    exact b.trans m
  · contradiction

theorem exact2 : directed 2 3 = 4 := by
  refine le_antisymm ((finite_upper (j := 1) (by decide)).trans (by decide +kernel)) ?_
  rw [directed_three]
  exact lower2

theorem exact3 : directed 3 3 = 9 := by
  refine le_antisymm ((finite_upper (j := 2) (by decide)).trans (by decide +kernel)) ?_
  rw [directed_three]
  exact lower3

theorem exact4 : directed 4 3 = 15 := by
  refine le_antisymm ((finite_upper (j := 3) (by decide)).trans (by decide +kernel)) ?_
  rw [directed_three]
  exact lower4

theorem exact5 : directed 5 3 = 23 := by
  refine le_antisymm ((finite_upper (j := 4) (by decide)).trans (by decide +kernel)) ?_
  rw [directed_three]
  exact lower5

theorem erdos112_at_6 : directed 6 3 ≤ 32 :=
  (finite_upper (j := 5) (by decide)).trans (by decide +kernel)

theorem erdos112_at_7 : directed 7 3 ≤ 43 :=
  (finite_upper (j := 6) (by decide)).trans (by decide +kernel)

theorem erdos112_at_8 : directed 8 3 ≤ 56 :=
  (finite_upper (j := 7) (by decide)).trans (by decide +kernel)

theorem interval9 : 61 ≤ directed 9 3 ∧ directed 9 3 ≤ 70 := by
  refine ⟨?_,(finite_upper (j := 8) (by decide)).trans (by decide +kernel)⟩
  rw [directed_three]
  exact k9_3

theorem interval10 : 68 ≤ directed 10 3 ∧ directed 10 3 ≤ 85 := by
  refine ⟨?_,(finite_upper (j := 9) (by decide)).trans (by decide +kernel)⟩
  rw [directed_three]
  exact k10_3

theorem interval11 : 79 ≤ directed 11 3 ∧ directed 11 3 ≤ 102 := by
  refine ⟨?_,(finite_upper (j := 10) (by decide)).trans (by decide +kernel)⟩
  rw [directed_three]
  exact k11_3

theorem interval12 : 86 ≤ directed 12 3 ∧ directed 12 3 ≤ 121 := by
  refine ⟨?_,(finite_upper (j := 11) (by decide)).trans (by decide +kernel)⟩
  rw [directed_three]
  exact k12_3

theorem interval13 : 103 ≤ directed 13 3 ∧ directed 13 3 ≤ 141 := by
  refine ⟨?_,(finite_upper (j := 12) (by decide)).trans (by decide +kernel)⟩
  rw [directed_three]
  exact k13_3

theorem interval14 : 110 ≤ directed 14 3 ∧ directed 14 3 ≤ 162 := by
  refine ⟨?_,(finite_upper (j := 13) (by decide)).trans (by decide +kernel)⟩
  rw [directed_three]
  exact k14_3

#print axioms exact1
#print axioms exact2
#print axioms exact3
#print axioms exact4
#print axioms exact5
#print axioms erdos112_at_7
#print axioms erdos112_at_8
#print axioms interval9
#print axioms interval14
end Bounds112
