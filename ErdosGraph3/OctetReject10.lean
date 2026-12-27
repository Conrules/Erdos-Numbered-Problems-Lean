import ErdosGraph3.OctetBatch

/-!
# Extension tests for priorities 46 through 50

Each test computes all admissible fifth rows in eight batches.
The final rejection checks that no four rows pass the pair tests.
-/

namespace Bounds811.Octet
open Finset

set_option Elab.async false
set_option maxRecDepth 8192

private theorem part46_0 : batch 46 (seed 46) group0 = [] := by
  decide +kernel

private theorem part46_1 : batch 46 (seed 46) group1 = [⟨25,50,131,21⟩] := by
  decide +kernel

private theorem part46_2 : batch 46 (seed 46) group2 = [⟨49,35,44,38⟩] := by
  decide +kernel

private theorem part46_3 : batch 46 (seed 46) group3 = [] := by
  decide +kernel

private theorem part46_4 : batch 46 (seed 46) group4 = [] := by
  decide +kernel

private theorem part46_5 : batch 46 (seed 46) group5 = [⟨134,35,44,38⟩,⟨134,196,44,38⟩] := by
  decide +kernel

private theorem part46_6 : batch 46 (seed 46) group6 = [] := by
  decide +kernel

private theorem part46_7 : batch 46 (seed 46) group7 = [] := by
  decide +kernel

private theorem reject46 : dead 46 (seed 46) 4 [⟨25,50,131,21⟩,⟨49,35,44,38⟩,⟨134,35,44,38⟩,⟨134,196,44,38⟩] := by
  decide +kernel

theorem fail46 : excluded 46 :=
  check_eight 46 part46_0 part46_1 part46_2 part46_3 part46_4 part46_5 part46_6 part46_7 reject46

private theorem part47_0 : batch 47 (seed 47) group0 = [] := by
  decide +kernel

private theorem part47_1 : batch 47 (seed 47) group1 = [] := by
  decide +kernel

private theorem part47_2 : batch 47 (seed 47) group2 = [] := by
  decide +kernel

private theorem part47_3 : batch 47 (seed 47) group3 = [] := by
  decide +kernel

private theorem part47_4 : batch 47 (seed 47) group4 = [] := by
  decide +kernel

private theorem part47_5 : batch 47 (seed 47) group5 = [] := by
  decide +kernel

private theorem part47_6 : batch 47 (seed 47) group6 = [] := by
  decide +kernel

private theorem part47_7 : batch 47 (seed 47) group7 = [] := by
  decide +kernel

private theorem reject47 : dead 47 (seed 47) 4 [] := by
  decide +kernel

theorem fail47 : excluded 47 :=
  check_eight 47 part47_0 part47_1 part47_2 part47_3 part47_4 part47_5 part47_6 part47_7 reject47

private theorem part48_0 : batch 48 (seed 48) group0 = [] := by
  decide +kernel

private theorem part48_1 : batch 48 (seed 48) group1 = [] := by
  decide +kernel

private theorem part48_2 : batch 48 (seed 48) group2 = [] := by
  decide +kernel

private theorem part48_3 : batch 48 (seed 48) group3 = [⟨69,14,13,196⟩,⟨69,81,13,196⟩] := by
  decide +kernel

private theorem part48_4 : batch 48 (seed 48) group4 = [] := by
  decide +kernel

private theorem part48_5 : batch 48 (seed 48) group5 = [] := by
  decide +kernel

private theorem part48_6 : batch 48 (seed 48) group6 = [] := by
  decide +kernel

private theorem part48_7 : batch 48 (seed 48) group7 = [] := by
  decide +kernel

private theorem reject48 : dead 48 (seed 48) 4 [⟨69,14,13,196⟩,⟨69,81,13,196⟩] := by
  decide +kernel

theorem fail48 : excluded 48 :=
  check_eight 48 part48_0 part48_1 part48_2 part48_3 part48_4 part48_5 part48_6 part48_7 reject48

private theorem part49_0 : batch 49 (seed 49) group0 = [] := by
  decide +kernel

private theorem part49_1 : batch 49 (seed 49) group1 = [⟨41,35,19,25⟩] := by
  decide +kernel

private theorem part49_2 : batch 49 (seed 49) group2 = [] := by
  decide +kernel

private theorem part49_3 : batch 49 (seed 49) group3 = [] := by
  decide +kernel

private theorem part49_4 : batch 49 (seed 49) group4 = [] := by
  decide +kernel

private theorem part49_5 : batch 49 (seed 49) group5 = [] := by
  decide +kernel

private theorem part49_6 : batch 49 (seed 49) group6 = [] := by
  decide +kernel

private theorem part49_7 : batch 49 (seed 49) group7 = [] := by
  decide +kernel

private theorem reject49 : dead 49 (seed 49) 4 [⟨41,35,19,25⟩] := by
  decide +kernel

theorem fail49 : excluded 49 :=
  check_eight 49 part49_0 part49_1 part49_2 part49_3 part49_4 part49_5 part49_6 part49_7 reject49

private theorem part50_0 : batch 50 (seed 50) group0 = [] := by
  decide +kernel

private theorem part50_1 : batch 50 (seed 50) group1 = [⟨37,70,50,134⟩] := by
  decide +kernel

private theorem part50_2 : batch 50 (seed 50) group2 = [] := by
  decide +kernel

private theorem part50_3 : batch 50 (seed 50) group3 = [] := by
  decide +kernel

private theorem part50_4 : batch 50 (seed 50) group4 = [] := by
  decide +kernel

private theorem part50_5 : batch 50 (seed 50) group5 = [] := by
  decide +kernel

private theorem part50_6 : batch 50 (seed 50) group6 = [⟨161,50,41,7⟩] := by
  decide +kernel

private theorem part50_7 : batch 50 (seed 50) group7 = [] := by
  decide +kernel

private theorem reject50 : dead 50 (seed 50) 4 [⟨37,70,50,134⟩,⟨161,50,41,7⟩] := by
  decide +kernel

theorem fail50 : excluded 50 :=
  check_eight 50 part50_0 part50_1 part50_2 part50_3 part50_4 part50_5 part50_6 part50_7 reject50

#print axioms fail46
#print axioms fail47
#print axioms fail48
#print axioms fail49
#print axioms fail50
end Bounds811.Octet
