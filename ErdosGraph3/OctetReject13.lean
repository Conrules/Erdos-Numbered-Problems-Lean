import ErdosGraph3.OctetBatch

/-!
# Extension tests for priorities 61 through 65

Each test computes all admissible fifth rows in eight batches.
The final rejection checks that no four rows pass the pair tests.
-/

namespace Bounds811.Octet
open Finset

set_option Elab.async false
set_option maxRecDepth 8192

private theorem part61_0 : batch 61 (seed 61) group0 = [] := by
  decide +kernel

private theorem part61_1 : batch 61 (seed 61) group1 = [⟨25,140,25,161⟩,⟨25,146,25,200⟩] := by
  decide +kernel

private theorem part61_2 : batch 61 (seed 61) group2 = [⟨42,140,146,42⟩,⟨42,161,200,42⟩] := by
  decide +kernel

private theorem part61_3 : batch 61 (seed 61) group3 = [] := by
  decide +kernel

private theorem part61_4 : batch 61 (seed 61) group4 = [] := by
  decide +kernel

private theorem part61_5 : batch 61 (seed 61) group5 = [⟨140,25,161,25⟩,⟨140,42,42,146⟩] := by
  decide +kernel

private theorem part61_6 : batch 61 (seed 61) group6 = [⟨146,25,200,25⟩,⟨161,42,42,200⟩] := by
  decide +kernel

private theorem part61_7 : batch 61 (seed 61) group7 = [] := by
  decide +kernel

private theorem reject61 : dead 61 (seed 61) 4 [⟨25,140,25,161⟩,⟨25,146,25,200⟩,⟨42,140,146,42⟩,⟨42,161,200,42⟩,⟨140,25,161,25⟩,⟨140,42,42,146⟩,⟨146,25,200,25⟩,⟨161,42,42,200⟩] := by
  decide +kernel

theorem fail61 : excluded 61 :=
  check_eight 61 part61_0 part61_1 part61_2 part61_3 part61_4 part61_5 part61_6 part61_7 reject61

private theorem part62_0 : batch 62 (seed 62) group0 = [⟨7,7,82,82⟩] := by
  decide +kernel

private theorem part62_1 : batch 62 (seed 62) group1 = [⟨25,76,25,76⟩] := by
  decide +kernel

private theorem part62_2 : batch 62 (seed 62) group2 = [] := by
  decide +kernel

private theorem part62_3 : batch 62 (seed 62) group3 = [] := by
  decide +kernel

private theorem part62_4 : batch 62 (seed 62) group4 = [] := by
  decide +kernel

private theorem part62_5 : batch 62 (seed 62) group5 = [] := by
  decide +kernel

private theorem part62_6 : batch 62 (seed 62) group6 = [] := by
  decide +kernel

private theorem part62_7 : batch 62 (seed 62) group7 = [] := by
  decide +kernel

private theorem reject62 : dead 62 (seed 62) 4 [⟨7,7,82,82⟩,⟨25,76,25,76⟩] := by
  decide +kernel

theorem fail62 : excluded 62 :=
  check_eight 62 part62_0 part62_1 part62_2 part62_3 part62_4 part62_5 part62_6 part62_7 reject62

private theorem part63_0 : batch 63 (seed 63) group0 = [⟨7,7,42,164⟩,⟨7,7,84,25⟩,⟨7,7,84,164⟩] := by
  decide +kernel

private theorem part63_1 : batch 63 (seed 63) group1 = [⟨25,42,25,42⟩] := by
  decide +kernel

private theorem part63_2 : batch 63 (seed 63) group2 = [⟨42,97,97,25⟩,⟨42,164,200,200⟩] := by
  decide +kernel

private theorem part63_3 : batch 63 (seed 63) group3 = [] := by
  decide +kernel

private theorem part63_4 : batch 63 (seed 63) group4 = [⟨84,25,200,200⟩,⟨84,97,97,25⟩,⟨84,97,97,164⟩,⟨84,164,200,200⟩] := by
  decide +kernel

private theorem part63_5 : batch 63 (seed 63) group5 = [] := by
  decide +kernel

private theorem part63_6 : batch 63 (seed 63) group6 = [] := by
  decide +kernel

private theorem part63_7 : batch 63 (seed 63) group7 = [] := by
  decide +kernel

private theorem reject63 : dead 63 (seed 63) 4 [⟨7,7,42,164⟩,⟨7,7,84,25⟩,⟨7,7,84,164⟩,⟨25,42,25,42⟩,⟨42,97,97,25⟩,⟨42,164,200,200⟩,⟨84,25,200,200⟩,⟨84,97,97,25⟩,⟨84,97,97,164⟩,⟨84,164,200,200⟩] := by
  decide +kernel

theorem fail63 : excluded 63 :=
  check_eight 63 part63_0 part63_1 part63_2 part63_3 part63_4 part63_5 part63_6 part63_7 reject63

private theorem part64_0 : batch 64 (seed 64) group0 = [⟨7,7,82,82⟩] := by
  decide +kernel

private theorem part64_1 : batch 64 (seed 64) group1 = [⟨25,82,25,7⟩] := by
  decide +kernel

private theorem part64_2 : batch 64 (seed 64) group2 = [] := by
  decide +kernel

private theorem part64_3 : batch 64 (seed 64) group3 = [⟨82,25,7,25⟩] := by
  decide +kernel

private theorem part64_4 : batch 64 (seed 64) group4 = [] := by
  decide +kernel

private theorem part64_5 : batch 64 (seed 64) group5 = [] := by
  decide +kernel

private theorem part64_6 : batch 64 (seed 64) group6 = [] := by
  decide +kernel

private theorem part64_7 : batch 64 (seed 64) group7 = [] := by
  decide +kernel

private theorem reject64 : dead 64 (seed 64) 4 [⟨7,7,82,82⟩,⟨25,82,25,7⟩,⟨82,25,7,25⟩] := by
  decide +kernel

theorem fail64 : excluded 64 :=
  check_eight 64 part64_0 part64_1 part64_2 part64_3 part64_4 part64_5 part64_6 part64_7 reject64

private theorem part65_0 : batch 65 (seed 65) group0 = [⟨7,7,42,140⟩,⟨7,7,84,97⟩,⟨7,7,84,140⟩] := by
  decide +kernel

private theorem part65_1 : batch 65 (seed 65) group1 = [⟨25,84,25,140⟩] := by
  decide +kernel

private theorem part65_2 : batch 65 (seed 65) group2 = [⟨42,97,97,42⟩] := by
  decide +kernel

private theorem part65_3 : batch 65 (seed 65) group3 = [] := by
  decide +kernel

private theorem part65_4 : batch 65 (seed 65) group4 = [] := by
  decide +kernel

private theorem part65_5 : batch 65 (seed 65) group5 = [⟨140,84,176,176⟩,⟨140,194,84,194⟩] := by
  decide +kernel

private theorem part65_6 : batch 65 (seed 65) group6 = [] := by
  decide +kernel

private theorem part65_7 : batch 65 (seed 65) group7 = [] := by
  decide +kernel

private theorem reject65 : dead 65 (seed 65) 4 [⟨7,7,42,140⟩,⟨7,7,84,97⟩,⟨7,7,84,140⟩,⟨25,84,25,140⟩,⟨42,97,97,42⟩,⟨140,84,176,176⟩,⟨140,194,84,194⟩] := by
  decide +kernel

theorem fail65 : excluded 65 :=
  check_eight 65 part65_0 part65_1 part65_2 part65_3 part65_4 part65_5 part65_6 part65_7 reject65

#print axioms fail61
#print axioms fail62
#print axioms fail63
#print axioms fail64
#print axioms fail65
end Bounds811.Octet
