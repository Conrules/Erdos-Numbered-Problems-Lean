import ErdosGraph3.OctetBatch

/-!
# Extension tests for priorities 41 through 45

Each test computes all admissible fifth rows in eight batches.
The final rejection checks that no four rows pass the pair tests.
-/

namespace Bounds811.Octet
open Finset

set_option Elab.async false
set_option maxRecDepth 8192

private theorem part41_0 : batch 41 (seed 41) group0 = [] := by
  decide +kernel

private theorem part41_1 : batch 41 (seed 41) group1 = [⟨25,44,35,22⟩] := by
  decide +kernel

private theorem part41_2 : batch 41 (seed 41) group2 = [] := by
  decide +kernel

private theorem part41_3 : batch 41 (seed 41) group3 = [] := by
  decide +kernel

private theorem part41_4 : batch 41 (seed 41) group4 = [] := by
  decide +kernel

private theorem part41_5 : batch 41 (seed 41) group5 = [] := by
  decide +kernel

private theorem part41_6 : batch 41 (seed 41) group6 = [] := by
  decide +kernel

private theorem part41_7 : batch 41 (seed 41) group7 = [] := by
  decide +kernel

private theorem reject41 : dead 41 (seed 41) 4 [⟨25,44,35,22⟩] := by
  decide +kernel

theorem fail41 : excluded 41 :=
  check_eight 41 part41_0 part41_1 part41_2 part41_3 part41_4 part41_5 part41_6 part41_7 reject41

private theorem part42_0 : batch 42 (seed 42) group0 = [] := by
  decide +kernel

private theorem part42_1 : batch 42 (seed 42) group1 = [] := by
  decide +kernel

private theorem part42_2 : batch 42 (seed 42) group2 = [⟨67,134,161,100⟩] := by
  decide +kernel

private theorem part42_3 : batch 42 (seed 42) group3 = [] := by
  decide +kernel

private theorem part42_4 : batch 42 (seed 42) group4 = [] := by
  decide +kernel

private theorem part42_5 : batch 42 (seed 42) group5 = [] := by
  decide +kernel

private theorem part42_6 : batch 42 (seed 42) group6 = [] := by
  decide +kernel

private theorem part42_7 : batch 42 (seed 42) group7 = [] := by
  decide +kernel

private theorem reject42 : dead 42 (seed 42) 4 [⟨67,134,161,100⟩] := by
  decide +kernel

theorem fail42 : excluded 42 :=
  check_eight 42 part42_0 part42_1 part42_2 part42_3 part42_4 part42_5 part42_6 part42_7 reject42

private theorem part43_0 : batch 43 (seed 43) group0 = [⟨22,35,19,14⟩,⟨22,148,19,14⟩] := by
  decide +kernel

private theorem part43_1 : batch 43 (seed 43) group1 = [] := by
  decide +kernel

private theorem part43_2 : batch 43 (seed 43) group2 = [] := by
  decide +kernel

private theorem part43_3 : batch 43 (seed 43) group3 = [] := by
  decide +kernel

private theorem part43_4 : batch 43 (seed 43) group4 = [] := by
  decide +kernel

private theorem part43_5 : batch 43 (seed 43) group5 = [] := by
  decide +kernel

private theorem part43_6 : batch 43 (seed 43) group6 = [] := by
  decide +kernel

private theorem part43_7 : batch 43 (seed 43) group7 = [] := by
  decide +kernel

private theorem reject43 : dead 43 (seed 43) 4 [⟨22,35,19,14⟩,⟨22,148,19,14⟩] := by
  decide +kernel

theorem fail43 : excluded 43 :=
  check_eight 43 part43_0 part43_1 part43_2 part43_3 part43_4 part43_5 part43_6 part43_7 reject43

private theorem part44_0 : batch 44 (seed 44) group0 = [] := by
  decide +kernel

private theorem part44_1 : batch 44 (seed 44) group1 = [] := by
  decide +kernel

private theorem part44_2 : batch 44 (seed 44) group2 = [] := by
  decide +kernel

private theorem part44_3 : batch 44 (seed 44) group3 = [⟨69,14,13,137⟩] := by
  decide +kernel

private theorem part44_4 : batch 44 (seed 44) group4 = [] := by
  decide +kernel

private theorem part44_5 : batch 44 (seed 44) group5 = [⟨133,14,13,73⟩] := by
  decide +kernel

private theorem part44_6 : batch 44 (seed 44) group6 = [] := by
  decide +kernel

private theorem part44_7 : batch 44 (seed 44) group7 = [] := by
  decide +kernel

private theorem reject44 : dead 44 (seed 44) 4 [⟨69,14,13,137⟩,⟨133,14,13,73⟩] := by
  decide +kernel

theorem fail44 : excluded 44 :=
  check_eight 44 part44_0 part44_1 part44_2 part44_3 part44_4 part44_5 part44_6 part44_7 reject44

private theorem part45_0 : batch 45 (seed 45) group0 = [] := by
  decide +kernel

private theorem part45_1 : batch 45 (seed 45) group1 = [⟨37,14,13,22⟩] := by
  decide +kernel

private theorem part45_2 : batch 45 (seed 45) group2 = [⟨49,35,44,137⟩,⟨49,35,146,137⟩] := by
  decide +kernel

private theorem part45_3 : batch 45 (seed 45) group3 = [⟨74,14,13,22⟩] := by
  decide +kernel

private theorem part45_4 : batch 45 (seed 45) group4 = [] := by
  decide +kernel

private theorem part45_5 : batch 45 (seed 45) group5 = [] := by
  decide +kernel

private theorem part45_6 : batch 45 (seed 45) group6 = [] := by
  decide +kernel

private theorem part45_7 : batch 45 (seed 45) group7 = [] := by
  decide +kernel

private theorem reject45 : dead 45 (seed 45) 4 [⟨37,14,13,22⟩,⟨49,35,44,137⟩,⟨49,35,146,137⟩,⟨74,14,13,22⟩] := by
  decide +kernel

theorem fail45 : excluded 45 :=
  check_eight 45 part45_0 part45_1 part45_2 part45_3 part45_4 part45_5 part45_6 part45_7 reject45

#print axioms fail41
#print axioms fail42
#print axioms fail43
#print axioms fail44
#print axioms fail45
end Bounds811.Octet
