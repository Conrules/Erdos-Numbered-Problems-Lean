import ErdosGraph3.OctetBatch

/-!
# Extension tests for priorities 56 through 60

Each test computes all admissible fifth rows in eight batches.
The final rejection checks that no four rows pass the pair tests.
-/

namespace Bounds811.Octet
open Finset

set_option Elab.async false
set_option maxRecDepth 8192

private theorem part56_0 : batch 56 (seed 56) group0 = [] := by
  decide +kernel

private theorem part56_1 : batch 56 (seed 56) group1 = [] := by
  decide +kernel

private theorem part56_2 : batch 56 (seed 56) group2 = [] := by
  decide +kernel

private theorem part56_3 : batch 56 (seed 56) group3 = [] := by
  decide +kernel

private theorem part56_4 : batch 56 (seed 56) group4 = [] := by
  decide +kernel

private theorem part56_5 : batch 56 (seed 56) group5 = [] := by
  decide +kernel

private theorem part56_6 : batch 56 (seed 56) group6 = [] := by
  decide +kernel

private theorem part56_7 : batch 56 (seed 56) group7 = [] := by
  decide +kernel

private theorem reject56 : dead 56 (seed 56) 4 [] := by
  decide +kernel

theorem fail56 : excluded 56 :=
  check_eight 56 part56_0 part56_1 part56_2 part56_3 part56_4 part56_5 part56_6 part56_7 reject56

private theorem part57_0 : batch 57 (seed 57) group0 = [] := by
  decide +kernel

private theorem part57_1 : batch 57 (seed 57) group1 = [⟨25,82,25,200⟩,⟨25,140,25,22⟩] := by
  decide +kernel

private theorem part57_2 : batch 57 (seed 57) group2 = [⟨42,97,200,42⟩,⟨42,140,37,42⟩] := by
  decide +kernel

private theorem part57_3 : batch 57 (seed 57) group3 = [⟨82,25,200,25⟩] := by
  decide +kernel

private theorem part57_4 : batch 57 (seed 57) group4 = [⟨97,42,42,200⟩] := by
  decide +kernel

private theorem part57_5 : batch 57 (seed 57) group5 = [⟨140,25,22,25⟩,⟨140,42,42,37⟩] := by
  decide +kernel

private theorem part57_6 : batch 57 (seed 57) group6 = [] := by
  decide +kernel

private theorem part57_7 : batch 57 (seed 57) group7 = [] := by
  decide +kernel

private theorem reject57 : dead 57 (seed 57) 4 [⟨25,82,25,200⟩,⟨25,140,25,22⟩,⟨42,97,200,42⟩,⟨42,140,37,42⟩,⟨82,25,200,25⟩,⟨97,42,42,200⟩,⟨140,25,22,25⟩,⟨140,42,42,37⟩] := by
  decide +kernel

theorem fail57 : excluded 57 :=
  check_eight 57 part57_0 part57_1 part57_2 part57_3 part57_4 part57_5 part57_6 part57_7 reject57

private theorem part58_0 : batch 58 (seed 58) group0 = [⟨7,7,82,82⟩] := by
  decide +kernel

private theorem part58_1 : batch 58 (seed 58) group1 = [] := by
  decide +kernel

private theorem part58_2 : batch 58 (seed 58) group2 = [⟨42,82,76,42⟩,⟨42,100,7,42⟩] := by
  decide +kernel

private theorem part58_3 : batch 58 (seed 58) group3 = [⟨76,42,42,7⟩,⟨82,42,42,100⟩] := by
  decide +kernel

private theorem part58_4 : batch 58 (seed 58) group4 = [] := by
  decide +kernel

private theorem part58_5 : batch 58 (seed 58) group5 = [] := by
  decide +kernel

private theorem part58_6 : batch 58 (seed 58) group6 = [] := by
  decide +kernel

private theorem part58_7 : batch 58 (seed 58) group7 = [] := by
  decide +kernel

private theorem reject58 : dead 58 (seed 58) 4 [⟨7,7,82,82⟩,⟨42,82,76,42⟩,⟨42,100,7,42⟩,⟨76,42,42,7⟩,⟨82,42,42,100⟩] := by
  decide +kernel

theorem fail58 : excluded 58 :=
  check_eight 58 part58_0 part58_1 part58_2 part58_3 part58_4 part58_5 part58_6 part58_7 reject58

private theorem part59_0 : batch 59 (seed 59) group0 = [⟨7,7,52,52⟩] := by
  decide +kernel

private theorem part59_1 : batch 59 (seed 59) group1 = [⟨25,42,25,42⟩] := by
  decide +kernel

private theorem part59_2 : batch 59 (seed 59) group2 = [⟨42,97,97,7⟩,⟨42,97,97,25⟩,⟨52,97,97,7⟩,⟨52,97,97,25⟩] := by
  decide +kernel

private theorem part59_3 : batch 59 (seed 59) group3 = [] := by
  decide +kernel

private theorem part59_4 : batch 59 (seed 59) group4 = [] := by
  decide +kernel

private theorem part59_5 : batch 59 (seed 59) group5 = [] := by
  decide +kernel

private theorem part59_6 : batch 59 (seed 59) group6 = [] := by
  decide +kernel

private theorem part59_7 : batch 59 (seed 59) group7 = [] := by
  decide +kernel

private theorem reject59 : dead 59 (seed 59) 4 [⟨7,7,52,52⟩,⟨25,42,25,42⟩,⟨42,97,97,7⟩,⟨42,97,97,25⟩,⟨52,97,97,7⟩,⟨52,97,97,25⟩] := by
  decide +kernel

theorem fail59 : excluded 59 :=
  check_eight 59 part59_0 part59_1 part59_2 part59_3 part59_4 part59_5 part59_6 part59_7 reject59

private theorem part60_0 : batch 60 (seed 60) group0 = [] := by
  decide +kernel

private theorem part60_1 : batch 60 (seed 60) group1 = [] := by
  decide +kernel

private theorem part60_2 : batch 60 (seed 60) group2 = [] := by
  decide +kernel

private theorem part60_3 : batch 60 (seed 60) group3 = [] := by
  decide +kernel

private theorem part60_4 : batch 60 (seed 60) group4 = [] := by
  decide +kernel

private theorem part60_5 : batch 60 (seed 60) group5 = [] := by
  decide +kernel

private theorem part60_6 : batch 60 (seed 60) group6 = [] := by
  decide +kernel

private theorem part60_7 : batch 60 (seed 60) group7 = [] := by
  decide +kernel

private theorem reject60 : dead 60 (seed 60) 4 [] := by
  decide +kernel

theorem fail60 : excluded 60 :=
  check_eight 60 part60_0 part60_1 part60_2 part60_3 part60_4 part60_5 part60_6 part60_7 reject60

#print axioms fail56
#print axioms fail57
#print axioms fail58
#print axioms fail59
#print axioms fail60
end Bounds811.Octet
