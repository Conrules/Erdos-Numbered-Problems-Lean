import ErdosGraph3.OctetBatch

/-!
# Extension tests for priorities 31 through 35

Each test computes all admissible fifth rows in eight batches.
The final rejection checks that no four rows pass the pair tests.
-/

namespace Bounds811.Octet
open Finset

set_option Elab.async false
set_option maxRecDepth 8192

private theorem part31_0 : batch 31 (seed 31) group0 = [] := by
  decide +kernel

private theorem part31_1 : batch 31 (seed 31) group1 = [] := by
  decide +kernel

private theorem part31_2 : batch 31 (seed 31) group2 = [⟨50,100,161,7⟩,⟨50,100,161,208⟩,⟨52,97,162,7⟩,⟨52,97,162,208⟩] := by
  decide +kernel

private theorem part31_3 : batch 31 (seed 31) group3 = [] := by
  decide +kernel

private theorem part31_4 : batch 31 (seed 31) group4 = [⟨97,74,84,74⟩] := by
  decide +kernel

private theorem part31_5 : batch 31 (seed 31) group5 = [] := by
  decide +kernel

private theorem part31_6 : batch 31 (seed 31) group6 = [⟨161,146,140,140⟩] := by
  decide +kernel

private theorem part31_7 : batch 31 (seed 31) group7 = [] := by
  decide +kernel

private theorem reject31 : dead 31 (seed 31) 4 [⟨50,100,161,7⟩,⟨50,100,161,208⟩,⟨52,97,162,7⟩,⟨52,97,162,208⟩,⟨97,74,84,74⟩,⟨161,146,140,140⟩] := by
  decide +kernel

theorem fail31 : excluded 31 :=
  check_eight 31 part31_0 part31_1 part31_2 part31_3 part31_4 part31_5 part31_6 part31_7 reject31

private theorem part32_0 : batch 32 (seed 32) group0 = [⟨7,7,42,97⟩,⟨7,7,82,25⟩] := by
  decide +kernel

private theorem part32_1 : batch 32 (seed 32) group1 = [⟨25,82,25,82⟩] := by
  decide +kernel

private theorem part32_2 : batch 32 (seed 32) group2 = [⟨42,97,97,42⟩] := by
  decide +kernel

private theorem part32_3 : batch 32 (seed 32) group3 = [⟨82,25,200,200⟩] := by
  decide +kernel

private theorem part32_4 : batch 32 (seed 32) group4 = [⟨97,42,200,200⟩] := by
  decide +kernel

private theorem part32_5 : batch 32 (seed 32) group5 = [] := by
  decide +kernel

private theorem part32_6 : batch 32 (seed 32) group6 = [] := by
  decide +kernel

private theorem part32_7 : batch 32 (seed 32) group7 = [] := by
  decide +kernel

private theorem reject32 : dead 32 (seed 32) 4 [⟨7,7,42,97⟩,⟨7,7,82,25⟩,⟨25,82,25,82⟩,⟨42,97,97,42⟩,⟨82,25,200,200⟩,⟨97,42,200,200⟩] := by
  decide +kernel

theorem fail32 : excluded 32 :=
  check_eight 32 part32_0 part32_1 part32_2 part32_3 part32_4 part32_5 part32_6 part32_7 reject32

private theorem part33_0 : batch 33 (seed 33) group0 = [⟨7,7,82,25⟩,⟨7,7,97,42⟩] := by
  decide +kernel

private theorem part33_1 : batch 33 (seed 33) group1 = [⟨25,82,25,82⟩] := by
  decide +kernel

private theorem part33_2 : batch 33 (seed 33) group2 = [⟨42,97,200,200⟩] := by
  decide +kernel

private theorem part33_3 : batch 33 (seed 33) group3 = [⟨82,25,200,200⟩] := by
  decide +kernel

private theorem part33_4 : batch 33 (seed 33) group4 = [⟨97,42,42,97⟩] := by
  decide +kernel

private theorem part33_5 : batch 33 (seed 33) group5 = [] := by
  decide +kernel

private theorem part33_6 : batch 33 (seed 33) group6 = [] := by
  decide +kernel

private theorem part33_7 : batch 33 (seed 33) group7 = [] := by
  decide +kernel

private theorem reject33 : dead 33 (seed 33) 4 [⟨7,7,82,25⟩,⟨7,7,97,42⟩,⟨25,82,25,82⟩,⟨42,97,200,200⟩,⟨82,25,200,200⟩,⟨97,42,42,97⟩] := by
  decide +kernel

theorem fail33 : excluded 33 :=
  check_eight 33 part33_0 part33_1 part33_2 part33_3 part33_4 part33_5 part33_6 part33_7 reject33

private theorem part34_0 : batch 34 (seed 34) group0 = [] := by
  decide +kernel

private theorem part34_1 : batch 34 (seed 34) group1 = [] := by
  decide +kernel

private theorem part34_2 : batch 34 (seed 34) group2 = [] := by
  decide +kernel

private theorem part34_3 : batch 34 (seed 34) group3 = [⟨82,100,73,7⟩,⟨82,100,73,56⟩] := by
  decide +kernel

private theorem part34_4 : batch 34 (seed 34) group4 = [⟨100,73,82,7⟩,⟨100,73,82,56⟩] := by
  decide +kernel

private theorem part34_5 : batch 34 (seed 34) group5 = [⟨145,162,140,56⟩] := by
  decide +kernel

private theorem part34_6 : batch 34 (seed 34) group6 = [⟨161,138,148,56⟩] := by
  decide +kernel

private theorem part34_7 : batch 34 (seed 34) group7 = [] := by
  decide +kernel

private theorem reject34 : dead 34 (seed 34) 4 [⟨82,100,73,7⟩,⟨82,100,73,56⟩,⟨100,73,82,7⟩,⟨100,73,82,56⟩,⟨145,162,140,56⟩,⟨161,138,148,56⟩] := by
  decide +kernel

theorem fail34 : excluded 34 :=
  check_eight 34 part34_0 part34_1 part34_2 part34_3 part34_4 part34_5 part34_6 part34_7 reject34

private theorem part35_0 : batch 35 (seed 35) group0 = [] := by
  decide +kernel

private theorem part35_1 : batch 35 (seed 35) group1 = [] := by
  decide +kernel

private theorem part35_2 : batch 35 (seed 35) group2 = [] := by
  decide +kernel

private theorem part35_3 : batch 35 (seed 35) group3 = [] := by
  decide +kernel

private theorem part35_4 : batch 35 (seed 35) group4 = [⟨97,84,70,164⟩,⟨97,84,145,67⟩,⟨97,84,145,164⟩,⟨97,137,70,164⟩,⟨97,137,145,164⟩] := by
  decide +kernel

private theorem part35_5 : batch 35 (seed 35) group5 = [⟨140,84,145,67⟩,⟨140,84,145,164⟩] := by
  decide +kernel

private theorem part35_6 : batch 35 (seed 35) group6 = [] := by
  decide +kernel

private theorem part35_7 : batch 35 (seed 35) group7 = [] := by
  decide +kernel

private theorem reject35 : dead 35 (seed 35) 4 [⟨97,84,70,164⟩,⟨97,84,145,67⟩,⟨97,84,145,164⟩,⟨97,137,70,164⟩,⟨97,137,145,164⟩,⟨140,84,145,67⟩,⟨140,84,145,164⟩] := by
  decide +kernel

theorem fail35 : excluded 35 :=
  check_eight 35 part35_0 part35_1 part35_2 part35_3 part35_4 part35_5 part35_6 part35_7 reject35

#print axioms fail31
#print axioms fail32
#print axioms fail33
#print axioms fail34
#print axioms fail35
end Bounds811.Octet
