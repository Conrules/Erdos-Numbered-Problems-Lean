import ErdosGraph3.OctetBatch

/-!
# Extension tests for priorities 16 through 20

Each test computes all admissible fifth rows in eight batches.
The final rejection checks that no four rows pass the pair tests.
-/

namespace Bounds811.Octet
open Finset

set_option Elab.async false
set_option maxRecDepth 8192

private theorem part16_0 : batch 16 (seed 16) group0 = [] := by
  decide +kernel

private theorem part16_1 : batch 16 (seed 16) group1 = [⟨25,50,131,161⟩] := by
  decide +kernel

private theorem part16_2 : batch 16 (seed 16) group2 = [] := by
  decide +kernel

private theorem part16_3 : batch 16 (seed 16) group3 = [] := by
  decide +kernel

private theorem part16_4 : batch 16 (seed 16) group4 = [⟨84,50,208,104⟩,⟨84,140,208,104⟩] := by
  decide +kernel

private theorem part16_5 : batch 16 (seed 16) group5 = [] := by
  decide +kernel

private theorem part16_6 : batch 16 (seed 16) group6 = [] := by
  decide +kernel

private theorem part16_7 : batch 16 (seed 16) group7 = [] := by
  decide +kernel

private theorem reject16 : dead 16 (seed 16) 4 [⟨25,50,131,161⟩,⟨84,50,208,104⟩,⟨84,140,208,104⟩] := by
  decide +kernel

theorem fail16 : excluded 16 :=
  check_eight 16 part16_0 part16_1 part16_2 part16_3 part16_4 part16_5 part16_6 part16_7 reject16

private theorem part17_0 : batch 17 (seed 17) group0 = [] := by
  decide +kernel

private theorem part17_1 : batch 17 (seed 17) group1 = [⟨25,44,88,112⟩] := by
  decide +kernel

private theorem part17_2 : batch 17 (seed 17) group2 = [] := by
  decide +kernel

private theorem part17_3 : batch 17 (seed 17) group3 = [] := by
  decide +kernel

private theorem part17_4 : batch 17 (seed 17) group4 = [⟨98,70,146,84⟩] := by
  decide +kernel

private theorem part17_5 : batch 17 (seed 17) group5 = [⟨133,70,146,84⟩] := by
  decide +kernel

private theorem part17_6 : batch 17 (seed 17) group6 = [] := by
  decide +kernel

private theorem part17_7 : batch 17 (seed 17) group7 = [] := by
  decide +kernel

private theorem reject17 : dead 17 (seed 17) 4 [⟨25,44,88,112⟩,⟨98,70,146,84⟩,⟨133,70,146,84⟩] := by
  decide +kernel

theorem fail17 : excluded 17 :=
  check_eight 17 part17_0 part17_1 part17_2 part17_3 part17_4 part17_5 part17_6 part17_7 reject17

private theorem part18_0 : batch 18 (seed 18) group0 = [] := by
  decide +kernel

private theorem part18_1 : batch 18 (seed 18) group1 = [⟨25,76,67,21⟩,⟨25,76,152,21⟩] := by
  decide +kernel

private theorem part18_2 : batch 18 (seed 18) group2 = [] := by
  decide +kernel

private theorem part18_3 : batch 18 (seed 18) group3 = [] := by
  decide +kernel

private theorem part18_4 : batch 18 (seed 18) group4 = [] := by
  decide +kernel

private theorem part18_5 : batch 18 (seed 18) group5 = [] := by
  decide +kernel

private theorem part18_6 : batch 18 (seed 18) group6 = [⟨161,52,38,148⟩,⟨161,52,81,148⟩] := by
  decide +kernel

private theorem part18_7 : batch 18 (seed 18) group7 = [] := by
  decide +kernel

private theorem reject18 : dead 18 (seed 18) 4 [⟨25,76,67,21⟩,⟨25,76,152,21⟩,⟨161,52,38,148⟩,⟨161,52,81,148⟩] := by
  decide +kernel

theorem fail18 : excluded 18 :=
  check_eight 18 part18_0 part18_1 part18_2 part18_3 part18_4 part18_5 part18_6 part18_7 reject18

private theorem part19_0 : batch 19 (seed 19) group0 = [] := by
  decide +kernel

private theorem part19_1 : batch 19 (seed 19) group1 = [⟨28,100,49,28⟩,⟨28,100,70,28⟩,⟨28,145,49,28⟩,⟨28,145,70,28⟩] := by
  decide +kernel

private theorem part19_2 : batch 19 (seed 19) group2 = [] := by
  decide +kernel

private theorem part19_3 : batch 19 (seed 19) group3 = [] := by
  decide +kernel

private theorem part19_4 : batch 19 (seed 19) group4 = [] := by
  decide +kernel

private theorem part19_5 : batch 19 (seed 19) group5 = [] := by
  decide +kernel

private theorem part19_6 : batch 19 (seed 19) group6 = [] := by
  decide +kernel

private theorem part19_7 : batch 19 (seed 19) group7 = [] := by
  decide +kernel

private theorem reject19 : dead 19 (seed 19) 4 [⟨28,100,49,28⟩,⟨28,100,70,28⟩,⟨28,145,49,28⟩,⟨28,145,70,28⟩] := by
  decide +kernel

theorem fail19 : excluded 19 :=
  check_eight 19 part19_0 part19_1 part19_2 part19_3 part19_4 part19_5 part19_6 part19_7 reject19

private theorem part20_0 : batch 20 (seed 20) group0 = [⟨7,7,82,25⟩,⟨7,7,97,42⟩] := by
  decide +kernel

private theorem part20_1 : batch 20 (seed 20) group1 = [⟨25,82,25,82⟩] := by
  decide +kernel

private theorem part20_2 : batch 20 (seed 20) group2 = [] := by
  decide +kernel

private theorem part20_3 : batch 20 (seed 20) group3 = [] := by
  decide +kernel

private theorem part20_4 : batch 20 (seed 20) group4 = [⟨97,42,42,97⟩] := by
  decide +kernel

private theorem part20_5 : batch 20 (seed 20) group5 = [] := by
  decide +kernel

private theorem part20_6 : batch 20 (seed 20) group6 = [] := by
  decide +kernel

private theorem part20_7 : batch 20 (seed 20) group7 = [] := by
  decide +kernel

private theorem reject20 : dead 20 (seed 20) 4 [⟨7,7,82,25⟩,⟨7,7,97,42⟩,⟨25,82,25,82⟩,⟨97,42,42,97⟩] := by
  decide +kernel

theorem fail20 : excluded 20 :=
  check_eight 20 part20_0 part20_1 part20_2 part20_3 part20_4 part20_5 part20_6 part20_7 reject20

#print axioms fail16
#print axioms fail17
#print axioms fail18
#print axioms fail19
#print axioms fail20
end Bounds811.Octet
