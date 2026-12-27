import ErdosGraph3.OctetBatch

/-!
# Extension tests for priorities 6 through 10

Each test computes all admissible fifth rows in eight batches.
The final rejection checks that no four rows pass the pair tests.
-/

namespace Bounds811.Octet
open Finset

set_option Elab.async false
set_option maxRecDepth 8192

private theorem part6_0 : batch 6 (seed 6) group0 = [] := by
  decide +kernel

private theorem part6_1 : batch 6 (seed 6) group1 = [] := by
  decide +kernel

private theorem part6_2 : batch 6 (seed 6) group2 = [] := by
  decide +kernel

private theorem part6_3 : batch 6 (seed 6) group3 = [] := by
  decide +kernel

private theorem part6_4 : batch 6 (seed 6) group4 = [] := by
  decide +kernel

private theorem part6_5 : batch 6 (seed 6) group5 = [] := by
  decide +kernel

private theorem part6_6 : batch 6 (seed 6) group6 = [] := by
  decide +kernel

private theorem part6_7 : batch 6 (seed 6) group7 = [] := by
  decide +kernel

private theorem reject6 : dead 6 (seed 6) 4 [] := by
  decide +kernel

theorem fail6 : excluded 6 :=
  check_eight 6 part6_0 part6_1 part6_2 part6_3 part6_4 part6_5 part6_6 part6_7 reject6

private theorem part7_0 : batch 7 (seed 7) group0 = [⟨7,7,146,146⟩] := by
  decide +kernel

private theorem part7_1 : batch 7 (seed 7) group1 = [⟨25,140,25,140⟩] := by
  decide +kernel

private theorem part7_2 : batch 7 (seed 7) group2 = [] := by
  decide +kernel

private theorem part7_3 : batch 7 (seed 7) group3 = [] := by
  decide +kernel

private theorem part7_4 : batch 7 (seed 7) group4 = [] := by
  decide +kernel

private theorem part7_5 : batch 7 (seed 7) group5 = [] := by
  decide +kernel

private theorem part7_6 : batch 7 (seed 7) group6 = [] := by
  decide +kernel

private theorem part7_7 : batch 7 (seed 7) group7 = [] := by
  decide +kernel

private theorem reject7 : dead 7 (seed 7) 4 [⟨7,7,146,146⟩,⟨25,140,25,140⟩] := by
  decide +kernel

theorem fail7 : excluded 7 :=
  check_eight 7 part7_0 part7_1 part7_2 part7_3 part7_4 part7_5 part7_6 part7_7 reject7

private theorem part8_0 : batch 8 (seed 8) group0 = [] := by
  decide +kernel

private theorem part8_1 : batch 8 (seed 8) group1 = [⟨25,82,25,82⟩] := by
  decide +kernel

private theorem part8_2 : batch 8 (seed 8) group2 = [⟨42,97,97,42⟩] := by
  decide +kernel

private theorem part8_3 : batch 8 (seed 8) group3 = [] := by
  decide +kernel

private theorem part8_4 : batch 8 (seed 8) group4 = [] := by
  decide +kernel

private theorem part8_5 : batch 8 (seed 8) group5 = [] := by
  decide +kernel

private theorem part8_6 : batch 8 (seed 8) group6 = [] := by
  decide +kernel

private theorem part8_7 : batch 8 (seed 8) group7 = [] := by
  decide +kernel

private theorem reject8 : dead 8 (seed 8) 4 [⟨25,82,25,82⟩,⟨42,97,97,42⟩] := by
  decide +kernel

theorem fail8 : excluded 8 :=
  check_eight 8 part8_0 part8_1 part8_2 part8_3 part8_4 part8_5 part8_6 part8_7 reject8

private theorem part9_0 : batch 9 (seed 9) group0 = [] := by
  decide +kernel

private theorem part9_1 : batch 9 (seed 9) group1 = [] := by
  decide +kernel

private theorem part9_2 : batch 9 (seed 9) group2 = [⟨44,161,22,11⟩,⟨44,161,41,11⟩] := by
  decide +kernel

private theorem part9_3 : batch 9 (seed 9) group3 = [] := by
  decide +kernel

private theorem part9_4 : batch 9 (seed 9) group4 = [] := by
  decide +kernel

private theorem part9_5 : batch 9 (seed 9) group5 = [] := by
  decide +kernel

private theorem part9_6 : batch 9 (seed 9) group6 = [] := by
  decide +kernel

private theorem part9_7 : batch 9 (seed 9) group7 = [] := by
  decide +kernel

private theorem reject9 : dead 9 (seed 9) 4 [⟨44,161,22,11⟩,⟨44,161,41,11⟩] := by
  decide +kernel

theorem fail9 : excluded 9 :=
  check_eight 9 part9_0 part9_1 part9_2 part9_3 part9_4 part9_5 part9_6 part9_7 reject9

private theorem part10_0 : batch 10 (seed 10) group0 = [⟨7,7,76,76⟩] := by
  decide +kernel

private theorem part10_1 : batch 10 (seed 10) group1 = [⟨25,82,25,82⟩] := by
  decide +kernel

private theorem part10_2 : batch 10 (seed 10) group2 = [⟨42,97,97,42⟩] := by
  decide +kernel

private theorem part10_3 : batch 10 (seed 10) group3 = [] := by
  decide +kernel

private theorem part10_4 : batch 10 (seed 10) group4 = [] := by
  decide +kernel

private theorem part10_5 : batch 10 (seed 10) group5 = [] := by
  decide +kernel

private theorem part10_6 : batch 10 (seed 10) group6 = [] := by
  decide +kernel

private theorem part10_7 : batch 10 (seed 10) group7 = [] := by
  decide +kernel

private theorem reject10 : dead 10 (seed 10) 4 [⟨7,7,76,76⟩,⟨25,82,25,82⟩,⟨42,97,97,42⟩] := by
  decide +kernel

theorem fail10 : excluded 10 :=
  check_eight 10 part10_0 part10_1 part10_2 part10_3 part10_4 part10_5 part10_6 part10_7 reject10

#print axioms fail6
#print axioms fail7
#print axioms fail8
#print axioms fail9
#print axioms fail10
end Bounds811.Octet
