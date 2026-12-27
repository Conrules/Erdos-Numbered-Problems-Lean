import ErdosGraph3.OctetBatch

/-!
# Extension tests for priorities 36 through 40

Each test computes all admissible fifth rows in eight batches.
The final rejection checks that no four rows pass the pair tests.
-/

namespace Bounds811.Octet
open Finset

set_option Elab.async false
set_option maxRecDepth 8192

private theorem part36_0 : batch 36 (seed 36) group0 = [⟨22,131,19,162⟩,⟨22,131,200,162⟩] := by
  decide +kernel

private theorem part36_1 : batch 36 (seed 36) group1 = [⟨25,76,56,73⟩] := by
  decide +kernel

private theorem part36_2 : batch 36 (seed 36) group2 = [] := by
  decide +kernel

private theorem part36_3 : batch 36 (seed 36) group3 = [] := by
  decide +kernel

private theorem part36_4 : batch 36 (seed 36) group4 = [] := by
  decide +kernel

private theorem part36_5 : batch 36 (seed 36) group5 = [⟨137,131,19,162⟩] := by
  decide +kernel

private theorem part36_6 : batch 36 (seed 36) group6 = [] := by
  decide +kernel

private theorem part36_7 : batch 36 (seed 36) group7 = [⟨194,76,56,73⟩,⟨194,76,67,73⟩] := by
  decide +kernel

private theorem reject36 : dead 36 (seed 36) 4 [⟨22,131,19,162⟩,⟨22,131,200,162⟩,⟨25,76,56,73⟩,⟨137,131,19,162⟩,⟨194,76,56,73⟩,⟨194,76,67,73⟩] := by
  decide +kernel

theorem fail36 : excluded 36 :=
  check_eight 36 part36_0 part36_1 part36_2 part36_3 part36_4 part36_5 part36_6 part36_7 reject36

private theorem part37_0 : batch 37 (seed 37) group0 = [] := by
  decide +kernel

private theorem part37_1 : batch 37 (seed 37) group1 = [] := by
  decide +kernel

private theorem part37_2 : batch 37 (seed 37) group2 = [] := by
  decide +kernel

private theorem part37_3 : batch 37 (seed 37) group3 = [] := by
  decide +kernel

private theorem part37_4 : batch 37 (seed 37) group4 = [⟨97,84,145,164⟩,⟨97,137,145,164⟩] := by
  decide +kernel

private theorem part37_5 : batch 37 (seed 37) group5 = [⟨140,84,145,164⟩] := by
  decide +kernel

private theorem part37_6 : batch 37 (seed 37) group6 = [] := by
  decide +kernel

private theorem part37_7 : batch 37 (seed 37) group7 = [] := by
  decide +kernel

private theorem reject37 : dead 37 (seed 37) 4 [⟨97,84,145,164⟩,⟨97,137,145,164⟩,⟨140,84,145,164⟩] := by
  decide +kernel

theorem fail37 : excluded 37 :=
  check_eight 37 part37_0 part37_1 part37_2 part37_3 part37_4 part37_5 part37_6 part37_7 reject37

private theorem part38_0 : batch 38 (seed 38) group0 = [] := by
  decide +kernel

private theorem part38_1 : batch 38 (seed 38) group1 = [] := by
  decide +kernel

private theorem part38_2 : batch 38 (seed 38) group2 = [] := by
  decide +kernel

private theorem part38_3 : batch 38 (seed 38) group3 = [] := by
  decide +kernel

private theorem part38_4 : batch 38 (seed 38) group4 = [⟨98,70,146,134⟩] := by
  decide +kernel

private theorem part38_5 : batch 38 (seed 38) group5 = [⟨133,70,146,134⟩] := by
  decide +kernel

private theorem part38_6 : batch 38 (seed 38) group6 = [] := by
  decide +kernel

private theorem part38_7 : batch 38 (seed 38) group7 = [] := by
  decide +kernel

private theorem reject38 : dead 38 (seed 38) 4 [⟨98,70,146,134⟩,⟨133,70,146,134⟩] := by
  decide +kernel

theorem fail38 : excluded 38 :=
  check_eight 38 part38_0 part38_1 part38_2 part38_3 part38_4 part38_5 part38_6 part38_7 reject38

private theorem part39_0 : batch 39 (seed 39) group0 = [] := by
  decide +kernel

private theorem part39_1 : batch 39 (seed 39) group1 = [⟨37,41,50,38⟩,⟨37,41,140,38⟩] := by
  decide +kernel

private theorem part39_2 : batch 39 (seed 39) group2 = [] := by
  decide +kernel

private theorem part39_3 : batch 39 (seed 39) group3 = [] := by
  decide +kernel

private theorem part39_4 : batch 39 (seed 39) group4 = [] := by
  decide +kernel

private theorem part39_5 : batch 39 (seed 39) group5 = [] := by
  decide +kernel

private theorem part39_6 : batch 39 (seed 39) group6 = [] := by
  decide +kernel

private theorem part39_7 : batch 39 (seed 39) group7 = [⟨194,41,140,38⟩] := by
  decide +kernel

private theorem reject39 : dead 39 (seed 39) 4 [⟨37,41,50,38⟩,⟨37,41,140,38⟩,⟨194,41,140,38⟩] := by
  decide +kernel

theorem fail39 : excluded 39 :=
  check_eight 39 part39_0 part39_1 part39_2 part39_3 part39_4 part39_5 part39_6 part39_7 reject39

private theorem part40_0 : batch 40 (seed 40) group0 = [] := by
  decide +kernel

private theorem part40_1 : batch 40 (seed 40) group1 = [] := by
  decide +kernel

private theorem part40_2 : batch 40 (seed 40) group2 = [] := by
  decide +kernel

private theorem part40_3 : batch 40 (seed 40) group3 = [] := by
  decide +kernel

private theorem part40_4 : batch 40 (seed 40) group4 = [] := by
  decide +kernel

private theorem part40_5 : batch 40 (seed 40) group5 = [] := by
  decide +kernel

private theorem part40_6 : batch 40 (seed 40) group6 = [] := by
  decide +kernel

private theorem part40_7 : batch 40 (seed 40) group7 = [] := by
  decide +kernel

private theorem reject40 : dead 40 (seed 40) 4 [] := by
  decide +kernel

theorem fail40 : excluded 40 :=
  check_eight 40 part40_0 part40_1 part40_2 part40_3 part40_4 part40_5 part40_6 part40_7 reject40

#print axioms fail36
#print axioms fail37
#print axioms fail38
#print axioms fail39
#print axioms fail40
end Bounds811.Octet
