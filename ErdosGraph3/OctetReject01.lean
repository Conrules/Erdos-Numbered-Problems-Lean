import ErdosGraph3.OctetBatch

/-!
# Extension tests for priorities 1 through 5

Each test computes all admissible fifth rows in eight batches.
The final rejection checks that no four rows pass the pair tests.
-/

namespace Bounds811.Octet
open Finset

set_option Elab.async false
set_option maxRecDepth 8192

private theorem part1_0 : batch 1 (seed 1) group0 = [] := by
  decide +kernel

private theorem part1_1 : batch 1 (seed 1) group1 = [] := by
  decide +kernel

private theorem part1_2 : batch 1 (seed 1) group2 = [] := by
  decide +kernel

private theorem part1_3 : batch 1 (seed 1) group3 = [] := by
  decide +kernel

private theorem part1_4 : batch 1 (seed 1) group4 = [] := by
  decide +kernel

private theorem part1_5 : batch 1 (seed 1) group5 = [] := by
  decide +kernel

private theorem part1_6 : batch 1 (seed 1) group6 = [] := by
  decide +kernel

private theorem part1_7 : batch 1 (seed 1) group7 = [] := by
  decide +kernel

private theorem reject1 : dead 1 (seed 1) 4 [] := by
  decide +kernel

theorem fail1 : excluded 1 :=
  check_eight 1 part1_0 part1_1 part1_2 part1_3 part1_4 part1_5 part1_6 part1_7 reject1

private theorem part2_0 : batch 2 (seed 2) group0 = [] := by
  decide +kernel

private theorem part2_1 : batch 2 (seed 2) group1 = [] := by
  decide +kernel

private theorem part2_2 : batch 2 (seed 2) group2 = [] := by
  decide +kernel

private theorem part2_3 : batch 2 (seed 2) group3 = [] := by
  decide +kernel

private theorem part2_4 : batch 2 (seed 2) group4 = [] := by
  decide +kernel

private theorem part2_5 : batch 2 (seed 2) group5 = [] := by
  decide +kernel

private theorem part2_6 : batch 2 (seed 2) group6 = [] := by
  decide +kernel

private theorem part2_7 : batch 2 (seed 2) group7 = [] := by
  decide +kernel

private theorem reject2 : dead 2 (seed 2) 4 [] := by
  decide +kernel

theorem fail2 : excluded 2 :=
  check_eight 2 part2_0 part2_1 part2_2 part2_3 part2_4 part2_5 part2_6 part2_7 reject2

private theorem part3_0 : batch 3 (seed 3) group0 = [] := by
  decide +kernel

private theorem part3_1 : batch 3 (seed 3) group1 = [] := by
  decide +kernel

private theorem part3_2 : batch 3 (seed 3) group2 = [] := by
  decide +kernel

private theorem part3_3 : batch 3 (seed 3) group3 = [] := by
  decide +kernel

private theorem part3_4 : batch 3 (seed 3) group4 = [] := by
  decide +kernel

private theorem part3_5 : batch 3 (seed 3) group5 = [] := by
  decide +kernel

private theorem part3_6 : batch 3 (seed 3) group6 = [] := by
  decide +kernel

private theorem part3_7 : batch 3 (seed 3) group7 = [] := by
  decide +kernel

private theorem reject3 : dead 3 (seed 3) 4 [] := by
  decide +kernel

theorem fail3 : excluded 3 :=
  check_eight 3 part3_0 part3_1 part3_2 part3_3 part3_4 part3_5 part3_6 part3_7 reject3

private theorem part4_0 : batch 4 (seed 4) group0 = [] := by
  decide +kernel

private theorem part4_1 : batch 4 (seed 4) group1 = [] := by
  decide +kernel

private theorem part4_2 : batch 4 (seed 4) group2 = [] := by
  decide +kernel

private theorem part4_3 : batch 4 (seed 4) group3 = [] := by
  decide +kernel

private theorem part4_4 : batch 4 (seed 4) group4 = [] := by
  decide +kernel

private theorem part4_5 : batch 4 (seed 4) group5 = [] := by
  decide +kernel

private theorem part4_6 : batch 4 (seed 4) group6 = [] := by
  decide +kernel

private theorem part4_7 : batch 4 (seed 4) group7 = [] := by
  decide +kernel

private theorem reject4 : dead 4 (seed 4) 4 [] := by
  decide +kernel

theorem fail4 : excluded 4 :=
  check_eight 4 part4_0 part4_1 part4_2 part4_3 part4_4 part4_5 part4_6 part4_7 reject4

private theorem part5_0 : batch 5 (seed 5) group0 = [] := by
  decide +kernel

private theorem part5_1 : batch 5 (seed 5) group1 = [] := by
  decide +kernel

private theorem part5_2 : batch 5 (seed 5) group2 = [] := by
  decide +kernel

private theorem part5_3 : batch 5 (seed 5) group3 = [] := by
  decide +kernel

private theorem part5_4 : batch 5 (seed 5) group4 = [] := by
  decide +kernel

private theorem part5_5 : batch 5 (seed 5) group5 = [] := by
  decide +kernel

private theorem part5_6 : batch 5 (seed 5) group6 = [] := by
  decide +kernel

private theorem part5_7 : batch 5 (seed 5) group7 = [] := by
  decide +kernel

private theorem reject5 : dead 5 (seed 5) 4 [] := by
  decide +kernel

theorem fail5 : excluded 5 :=
  check_eight 5 part5_0 part5_1 part5_2 part5_3 part5_4 part5_5 part5_6 part5_7 reject5

#print axioms fail1
#print axioms fail2
#print axioms fail3
#print axioms fail4
#print axioms fail5
end Bounds811.Octet
