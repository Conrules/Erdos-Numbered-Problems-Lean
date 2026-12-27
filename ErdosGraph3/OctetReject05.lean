import ErdosGraph3.OctetBatch

/-!
# Extension tests for priorities 21 through 25

Each test computes all admissible fifth rows in eight batches.
The final rejection checks that no four rows pass the pair tests.
-/

namespace Bounds811.Octet
open Finset

set_option Elab.async false
set_option maxRecDepth 8192

private theorem part21_0 : batch 21 (seed 21) group0 = [] := by
  decide +kernel

private theorem part21_1 : batch 21 (seed 21) group1 = [⟨37,14,50,56⟩] := by
  decide +kernel

private theorem part21_2 : batch 21 (seed 21) group2 = [⟨49,35,44,11⟩] := by
  decide +kernel

private theorem part21_3 : batch 21 (seed 21) group3 = [⟨70,35,44,11⟩] := by
  decide +kernel

private theorem part21_4 : batch 21 (seed 21) group4 = [] := by
  decide +kernel

private theorem part21_5 : batch 21 (seed 21) group5 = [⟨138,193,134,7⟩] := by
  decide +kernel

private theorem part21_6 : batch 21 (seed 21) group6 = [] := by
  decide +kernel

private theorem part21_7 : batch 21 (seed 21) group7 = [] := by
  decide +kernel

private theorem reject21 : dead 21 (seed 21) 4 [⟨37,14,50,56⟩,⟨49,35,44,11⟩,⟨70,35,44,11⟩,⟨138,193,134,7⟩] := by
  decide +kernel

theorem fail21 : excluded 21 :=
  check_eight 21 part21_0 part21_1 part21_2 part21_3 part21_4 part21_5 part21_6 part21_7 reject21

private theorem part22_0 : batch 22 (seed 22) group0 = [⟨19,49,22,11⟩] := by
  decide +kernel

private theorem part22_1 : batch 22 (seed 22) group1 = [] := by
  decide +kernel

private theorem part22_2 : batch 22 (seed 22) group2 = [⟨44,14,22,11⟩,⟨44,49,22,11⟩,⟨44,49,22,52⟩,⟨44,49,41,11⟩] := by
  decide +kernel

private theorem part22_3 : batch 22 (seed 22) group3 = [] := by
  decide +kernel

private theorem part22_4 : batch 22 (seed 22) group4 = [] := by
  decide +kernel

private theorem part22_5 : batch 22 (seed 22) group5 = [] := by
  decide +kernel

private theorem part22_6 : batch 22 (seed 22) group6 = [] := by
  decide +kernel

private theorem part22_7 : batch 22 (seed 22) group7 = [] := by
  decide +kernel

private theorem reject22 : dead 22 (seed 22) 4 [⟨19,49,22,11⟩,⟨44,14,22,11⟩,⟨44,49,22,11⟩,⟨44,49,22,52⟩,⟨44,49,41,11⟩] := by
  decide +kernel

theorem fail22 : excluded 22 :=
  check_eight 22 part22_0 part22_1 part22_2 part22_3 part22_4 part22_5 part22_6 part22_7 reject22

private theorem part23_0 : batch 23 (seed 23) group0 = [] := by
  decide +kernel

private theorem part23_1 : batch 23 (seed 23) group1 = [⟨41,74,140,74⟩] := by
  decide +kernel

private theorem part23_2 : batch 23 (seed 23) group2 = [⟨49,146,84,84⟩] := by
  decide +kernel

private theorem part23_3 : batch 23 (seed 23) group3 = [] := by
  decide +kernel

private theorem part23_4 : batch 23 (seed 23) group4 = [] := by
  decide +kernel

private theorem part23_5 : batch 23 (seed 23) group5 = [] := by
  decide +kernel

private theorem part23_6 : batch 23 (seed 23) group6 = [] := by
  decide +kernel

private theorem part23_7 : batch 23 (seed 23) group7 = [⟨193,146,164,56⟩,⟨193,146,164,193⟩,⟨193,162,140,56⟩,⟨193,162,140,193⟩] := by
  decide +kernel

private theorem reject23 : dead 23 (seed 23) 4 [⟨41,74,140,74⟩,⟨49,146,84,84⟩,⟨193,146,164,56⟩,⟨193,146,164,193⟩,⟨193,162,140,56⟩,⟨193,162,140,193⟩] := by
  decide +kernel

theorem fail23 : excluded 23 :=
  check_eight 23 part23_0 part23_1 part23_2 part23_3 part23_4 part23_5 part23_6 part23_7 reject23

private theorem part24_0 : batch 24 (seed 24) group0 = [] := by
  decide +kernel

private theorem part24_1 : batch 24 (seed 24) group1 = [⟨25,140,88,208⟩,⟨37,70,50,84⟩] := by
  decide +kernel

private theorem part24_2 : batch 24 (seed 24) group2 = [⟨50,25,37,50⟩,⟨50,25,152,50⟩,⟨50,100,37,50⟩] := by
  decide +kernel

private theorem part24_3 : batch 24 (seed 24) group3 = [] := by
  decide +kernel

private theorem part24_4 : batch 24 (seed 24) group4 = [] := by
  decide +kernel

private theorem part24_5 : batch 24 (seed 24) group5 = [] := by
  decide +kernel

private theorem part24_6 : batch 24 (seed 24) group6 = [] := by
  decide +kernel

private theorem part24_7 : batch 24 (seed 24) group7 = [⟨194,70,50,84⟩] := by
  decide +kernel

private theorem reject24 : dead 24 (seed 24) 4 [⟨25,140,88,208⟩,⟨37,70,50,84⟩,⟨50,25,37,50⟩,⟨50,25,152,50⟩,⟨50,100,37,50⟩,⟨194,70,50,84⟩] := by
  decide +kernel

theorem fail24 : excluded 24 :=
  check_eight 24 part24_0 part24_1 part24_2 part24_3 part24_4 part24_5 part24_6 part24_7 reject24

private theorem part25_0 : batch 25 (seed 25) group0 = [] := by
  decide +kernel

private theorem part25_1 : batch 25 (seed 25) group1 = [⟨38,100,82,50⟩] := by
  decide +kernel

private theorem part25_2 : batch 25 (seed 25) group2 = [] := by
  decide +kernel

private theorem part25_3 : batch 25 (seed 25) group3 = [] := by
  decide +kernel

private theorem part25_4 : batch 25 (seed 25) group4 = [⟨98,70,44,11⟩] := by
  decide +kernel

private theorem part25_5 : batch 25 (seed 25) group5 = [⟨133,70,44,11⟩,⟨133,137,44,11⟩] := by
  decide +kernel

private theorem part25_6 : batch 25 (seed 25) group6 = [⟨161,146,137,25⟩] := by
  decide +kernel

private theorem part25_7 : batch 25 (seed 25) group7 = [] := by
  decide +kernel

private theorem reject25 : dead 25 (seed 25) 4 [⟨38,100,82,50⟩,⟨98,70,44,11⟩,⟨133,70,44,11⟩,⟨133,137,44,11⟩,⟨161,146,137,25⟩] := by
  decide +kernel

theorem fail25 : excluded 25 :=
  check_eight 25 part25_0 part25_1 part25_2 part25_3 part25_4 part25_5 part25_6 part25_7 reject25

#print axioms fail21
#print axioms fail22
#print axioms fail23
#print axioms fail24
#print axioms fail25
end Bounds811.Octet
