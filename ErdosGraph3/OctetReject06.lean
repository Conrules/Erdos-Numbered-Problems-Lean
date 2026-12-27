import ErdosGraph3.OctetBatch

/-!
# Extension tests for priorities 26 through 30

Each test computes all admissible fifth rows in eight batches.
The final rejection checks that no four rows pass the pair tests.
-/

namespace Bounds811.Octet
open Finset

set_option Elab.async false
set_option maxRecDepth 8192

private theorem part26_0 : batch 26 (seed 26) group0 = [⟨22,67,76,76⟩] := by
  decide +kernel

private theorem part26_1 : batch 26 (seed 26) group1 = [⟨38,67,76,76⟩,⟨38,164,76,76⟩] := by
  decide +kernel

private theorem part26_2 : batch 26 (seed 26) group2 = [] := by
  decide +kernel

private theorem part26_3 : batch 26 (seed 26) group3 = [] := by
  decide +kernel

private theorem part26_4 : batch 26 (seed 26) group4 = [] := by
  decide +kernel

private theorem part26_5 : batch 26 (seed 26) group5 = [] := by
  decide +kernel

private theorem part26_6 : batch 26 (seed 26) group6 = [⟨161,52,38,148⟩,⟨161,52,81,148⟩] := by
  decide +kernel

private theorem part26_7 : batch 26 (seed 26) group7 = [] := by
  decide +kernel

private theorem reject26 : dead 26 (seed 26) 4 [⟨22,67,76,76⟩,⟨38,67,76,76⟩,⟨38,164,76,76⟩,⟨161,52,38,148⟩,⟨161,52,81,148⟩] := by
  decide +kernel

theorem fail26 : excluded 26 :=
  check_eight 26 part26_0 part26_1 part26_2 part26_3 part26_4 part26_5 part26_6 part26_7 reject26

private theorem part27_0 : batch 27 (seed 27) group0 = [] := by
  decide +kernel

private theorem part27_1 : batch 27 (seed 27) group1 = [⟨38,131,140,11⟩] := by
  decide +kernel

private theorem part27_2 : batch 27 (seed 27) group2 = [] := by
  decide +kernel

private theorem part27_3 : batch 27 (seed 27) group3 = [] := by
  decide +kernel

private theorem part27_4 : batch 27 (seed 27) group4 = [⟨97,137,145,97⟩] := by
  decide +kernel

private theorem part27_5 : batch 27 (seed 27) group5 = [⟨133,14,146,152⟩,⟨145,131,140,11⟩] := by
  decide +kernel

private theorem part27_6 : batch 27 (seed 27) group6 = [] := by
  decide +kernel

private theorem part27_7 : batch 27 (seed 27) group7 = [] := by
  decide +kernel

private theorem reject27 : dead 27 (seed 27) 4 [⟨38,131,140,11⟩,⟨97,137,145,97⟩,⟨133,14,146,152⟩,⟨145,131,140,11⟩] := by
  decide +kernel

theorem fail27 : excluded 27 :=
  check_eight 27 part27_0 part27_1 part27_2 part27_3 part27_4 part27_5 part27_6 part27_7 reject27

private theorem part28_0 : batch 28 (seed 28) group0 = [] := by
  decide +kernel

private theorem part28_1 : batch 28 (seed 28) group1 = [⟨37,41,76,69⟩] := by
  decide +kernel

private theorem part28_2 : batch 28 (seed 28) group2 = [] := by
  decide +kernel

private theorem part28_3 : batch 28 (seed 28) group3 = [] := by
  decide +kernel

private theorem part28_4 : batch 28 (seed 28) group4 = [] := by
  decide +kernel

private theorem part28_5 : batch 28 (seed 28) group5 = [] := by
  decide +kernel

private theorem part28_6 : batch 28 (seed 28) group6 = [] := by
  decide +kernel

private theorem part28_7 : batch 28 (seed 28) group7 = [] := by
  decide +kernel

private theorem reject28 : dead 28 (seed 28) 4 [⟨37,41,76,69⟩] := by
  decide +kernel

theorem fail28 : excluded 28 :=
  check_eight 28 part28_0 part28_1 part28_2 part28_3 part28_4 part28_5 part28_6 part28_7 reject28

private theorem part29_0 : batch 29 (seed 29) group0 = [] := by
  decide +kernel

private theorem part29_1 : batch 29 (seed 29) group1 = [] := by
  decide +kernel

private theorem part29_2 : batch 29 (seed 29) group2 = [] := by
  decide +kernel

private theorem part29_3 : batch 29 (seed 29) group3 = [⟨69,73,44,35⟩,⟨69,73,44,196⟩,⟨69,73,82,35⟩,⟨69,134,44,35⟩,⟨69,134,82,35⟩] := by
  decide +kernel

private theorem part29_4 : batch 29 (seed 29) group4 = [] := by
  decide +kernel

private theorem part29_5 : batch 29 (seed 29) group5 = [] := by
  decide +kernel

private theorem part29_6 : batch 29 (seed 29) group6 = [] := by
  decide +kernel

private theorem part29_7 : batch 29 (seed 29) group7 = [] := by
  decide +kernel

private theorem reject29 : dead 29 (seed 29) 4 [⟨69,73,44,35⟩,⟨69,73,44,196⟩,⟨69,73,82,35⟩,⟨69,134,44,35⟩,⟨69,134,82,35⟩] := by
  decide +kernel

theorem fail29 : excluded 29 :=
  check_eight 29 part29_0 part29_1 part29_2 part29_3 part29_4 part29_5 part29_6 part29_7 reject29

private theorem part30_0 : batch 30 (seed 30) group0 = [⟨22,52,19,25⟩,⟨22,67,19,25⟩,⟨22,131,19,25⟩] := by
  decide +kernel

private theorem part30_1 : batch 30 (seed 30) group1 = [] := by
  decide +kernel

private theorem part30_2 : batch 30 (seed 30) group2 = [⟨49,35,44,38⟩] := by
  decide +kernel

private theorem part30_3 : batch 30 (seed 30) group3 = [⟨70,35,44,38⟩] := by
  decide +kernel

private theorem part30_4 : batch 30 (seed 30) group4 = [] := by
  decide +kernel

private theorem part30_5 : batch 30 (seed 30) group5 = [⟨134,35,44,38⟩] := by
  decide +kernel

private theorem part30_6 : batch 30 (seed 30) group6 = [] := by
  decide +kernel

private theorem part30_7 : batch 30 (seed 30) group7 = [] := by
  decide +kernel

private theorem reject30 : dead 30 (seed 30) 4 [⟨22,52,19,25⟩,⟨22,67,19,25⟩,⟨22,131,19,25⟩,⟨49,35,44,38⟩,⟨70,35,44,38⟩,⟨134,35,44,38⟩] := by
  decide +kernel

theorem fail30 : excluded 30 :=
  check_eight 30 part30_0 part30_1 part30_2 part30_3 part30_4 part30_5 part30_6 part30_7 reject30

#print axioms fail26
#print axioms fail27
#print axioms fail28
#print axioms fail29
#print axioms fail30
end Bounds811.Octet
