import ErdosGraph3.OctetBatch

/-!
# Extension tests for priorities 11 through 15

Each test computes all admissible fifth rows in eight batches.
The final rejection checks that no four rows pass the pair tests.
-/

namespace Bounds811.Octet
open Finset

set_option Elab.async false
set_option maxRecDepth 8192

private theorem part11_0 : batch 11 (seed 11) group0 = [] := by
  decide +kernel

private theorem part11_1 : batch 11 (seed 11) group1 = [] := by
  decide +kernel

private theorem part11_2 : batch 11 (seed 11) group2 = [⟨49,19,133,193⟩] := by
  decide +kernel

private theorem part11_3 : batch 11 (seed 11) group3 = [⟨81,161,73,131⟩] := by
  decide +kernel

private theorem part11_4 : batch 11 (seed 11) group4 = [⟨97,137,145,37⟩] := by
  decide +kernel

private theorem part11_5 : batch 11 (seed 11) group5 = [] := by
  decide +kernel

private theorem part11_6 : batch 11 (seed 11) group6 = [] := by
  decide +kernel

private theorem part11_7 : batch 11 (seed 11) group7 = [] := by
  decide +kernel

private theorem reject11 : dead 11 (seed 11) 4 [⟨49,19,133,193⟩,⟨81,161,73,131⟩,⟨97,137,145,37⟩] := by
  decide +kernel

theorem fail11 : excluded 11 :=
  check_eight 11 part11_0 part11_1 part11_2 part11_3 part11_4 part11_5 part11_6 part11_7 reject11

private theorem part12_0 : batch 12 (seed 12) group0 = [] := by
  decide +kernel

private theorem part12_1 : batch 12 (seed 12) group1 = [] := by
  decide +kernel

private theorem part12_2 : batch 12 (seed 12) group2 = [⟨50,100,37,42⟩] := by
  decide +kernel

private theorem part12_3 : batch 12 (seed 12) group3 = [⟨82,22,49,25⟩] := by
  decide +kernel

private theorem part12_4 : batch 12 (seed 12) group4 = [⟨98,76,67,88⟩] := by
  decide +kernel

private theorem part12_5 : batch 12 (seed 12) group5 = [] := by
  decide +kernel

private theorem part12_6 : batch 12 (seed 12) group6 = [] := by
  decide +kernel

private theorem part12_7 : batch 12 (seed 12) group7 = [] := by
  decide +kernel

private theorem reject12 : dead 12 (seed 12) 4 [⟨50,100,37,42⟩,⟨82,22,49,25⟩,⟨98,76,67,88⟩] := by
  decide +kernel

theorem fail12 : excluded 12 :=
  check_eight 12 part12_0 part12_1 part12_2 part12_3 part12_4 part12_5 part12_6 part12_7 reject12

private theorem part13_0 : batch 13 (seed 13) group0 = [] := by
  decide +kernel

private theorem part13_1 : batch 13 (seed 13) group1 = [] := by
  decide +kernel

private theorem part13_2 : batch 13 (seed 13) group2 = [⟨42,97,137,25⟩,⟨42,146,137,25⟩] := by
  decide +kernel

private theorem part13_3 : batch 13 (seed 13) group3 = [] := by
  decide +kernel

private theorem part13_4 : batch 13 (seed 13) group4 = [] := by
  decide +kernel

private theorem part13_5 : batch 13 (seed 13) group5 = [] := by
  decide +kernel

private theorem part13_6 : batch 13 (seed 13) group6 = [⟨164,97,196,7⟩,⟨164,146,196,7⟩] := by
  decide +kernel

private theorem part13_7 : batch 13 (seed 13) group7 = [] := by
  decide +kernel

private theorem reject13 : dead 13 (seed 13) 4 [⟨42,97,137,25⟩,⟨42,146,137,25⟩,⟨164,97,196,7⟩,⟨164,146,196,7⟩] := by
  decide +kernel

theorem fail13 : excluded 13 :=
  check_eight 13 part13_0 part13_1 part13_2 part13_3 part13_4 part13_5 part13_6 part13_7 reject13

private theorem part14_0 : batch 14 (seed 14) group0 = [] := by
  decide +kernel

private theorem part14_1 : batch 14 (seed 14) group1 = [] := by
  decide +kernel

private theorem part14_2 : batch 14 (seed 14) group2 = [] := by
  decide +kernel

private theorem part14_3 : batch 14 (seed 14) group3 = [⟨82,76,26,52⟩,⟨82,76,26,138⟩] := by
  decide +kernel

private theorem part14_4 : batch 14 (seed 14) group4 = [] := by
  decide +kernel

private theorem part14_5 : batch 14 (seed 14) group5 = [] := by
  decide +kernel

private theorem part14_6 : batch 14 (seed 14) group6 = [] := by
  decide +kernel

private theorem part14_7 : batch 14 (seed 14) group7 = [⟨194,67,145,22⟩] := by
  decide +kernel

private theorem reject14 : dead 14 (seed 14) 4 [⟨82,76,26,52⟩,⟨82,76,26,138⟩,⟨194,67,145,22⟩] := by
  decide +kernel

theorem fail14 : excluded 14 :=
  check_eight 14 part14_0 part14_1 part14_2 part14_3 part14_4 part14_5 part14_6 part14_7 reject14

private theorem part15_0 : batch 15 (seed 15) group0 = [⟨14,133,148,25⟩] := by
  decide +kernel

private theorem part15_1 : batch 15 (seed 15) group1 = [] := by
  decide +kernel

private theorem part15_2 : batch 15 (seed 15) group2 = [] := by
  decide +kernel

private theorem part15_3 : batch 15 (seed 15) group3 = [] := by
  decide +kernel

private theorem part15_4 : batch 15 (seed 15) group4 = [⟨104,168,50,194⟩] := by
  decide +kernel

private theorem part15_5 : batch 15 (seed 15) group5 = [] := by
  decide +kernel

private theorem part15_6 : batch 15 (seed 15) group6 = [] := by
  decide +kernel

private theorem part15_7 : batch 15 (seed 15) group7 = [] := by
  decide +kernel

private theorem reject15 : dead 15 (seed 15) 4 [⟨14,133,148,25⟩,⟨104,168,50,194⟩] := by
  decide +kernel

theorem fail15 : excluded 15 :=
  check_eight 15 part15_0 part15_1 part15_2 part15_3 part15_4 part15_5 part15_6 part15_7 reject15

#print axioms fail11
#print axioms fail12
#print axioms fail13
#print axioms fail14
#print axioms fail15
end Bounds811.Octet
