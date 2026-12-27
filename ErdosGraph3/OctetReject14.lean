import ErdosGraph3.OctetBatch

/-!
# Extension tests for priorities 66 through 69

Each test computes all admissible fifth rows in eight batches.
The final rejection checks that no four rows pass the pair tests.
-/

namespace Bounds811.Octet
open Finset

set_option Elab.async false
set_option maxRecDepth 8192

private theorem part66_0 : batch 66 (seed 66) group0 = [⟨7,7,140,84⟩] := by
  decide +kernel

private theorem part66_1 : batch 66 (seed 66) group1 = [] := by
  decide +kernel

private theorem part66_2 : batch 66 (seed 66) group2 = [] := by
  decide +kernel

private theorem part66_3 : batch 66 (seed 66) group3 = [] := by
  decide +kernel

private theorem part66_4 : batch 66 (seed 66) group4 = [⟨97,42,42,97⟩] := by
  decide +kernel

private theorem part66_5 : batch 66 (seed 66) group5 = [] := by
  decide +kernel

private theorem part66_6 : batch 66 (seed 66) group6 = [] := by
  decide +kernel

private theorem part66_7 : batch 66 (seed 66) group7 = [] := by
  decide +kernel

private theorem reject66 : dead 66 (seed 66) 4 [⟨7,7,140,84⟩,⟨97,42,42,97⟩] := by
  decide +kernel

theorem fail66 : excluded 66 :=
  check_eight 66 part66_0 part66_1 part66_2 part66_3 part66_4 part66_5 part66_6 part66_7 reject66

private theorem part67_0 : batch 67 (seed 67) group0 = [] := by
  decide +kernel

private theorem part67_1 : batch 67 (seed 67) group1 = [⟨25,84,97,25⟩] := by
  decide +kernel

private theorem part67_2 : batch 67 (seed 67) group2 = [] := by
  decide +kernel

private theorem part67_3 : batch 67 (seed 67) group3 = [] := by
  decide +kernel

private theorem part67_4 : batch 67 (seed 67) group4 = [⟨84,97,25,97⟩] := by
  decide +kernel

private theorem part67_5 : batch 67 (seed 67) group5 = [] := by
  decide +kernel

private theorem part67_6 : batch 67 (seed 67) group6 = [] := by
  decide +kernel

private theorem part67_7 : batch 67 (seed 67) group7 = [] := by
  decide +kernel

private theorem reject67 : dead 67 (seed 67) 4 [⟨25,84,97,25⟩,⟨84,97,25,97⟩] := by
  decide +kernel

theorem fail67 : excluded 67 :=
  check_eight 67 part67_0 part67_1 part67_2 part67_3 part67_4 part67_5 part67_6 part67_7 reject67

private theorem part68_0 : batch 68 (seed 68) group0 = [] := by
  decide +kernel

private theorem part68_1 : batch 68 (seed 68) group1 = [] := by
  decide +kernel

private theorem part68_2 : batch 68 (seed 68) group2 = [⟨42,76,25,112⟩] := by
  decide +kernel

private theorem part68_3 : batch 68 (seed 68) group3 = [⟨76,25,42,112⟩] := by
  decide +kernel

private theorem part68_4 : batch 68 (seed 68) group4 = [] := by
  decide +kernel

private theorem part68_5 : batch 68 (seed 68) group5 = [] := by
  decide +kernel

private theorem part68_6 : batch 68 (seed 68) group6 = [⟨146,164,193,7⟩,⟨148,161,194,7⟩] := by
  decide +kernel

private theorem part68_7 : batch 68 (seed 68) group7 = [] := by
  decide +kernel

private theorem reject68 : dead 68 (seed 68) 4 [⟨42,76,25,112⟩,⟨76,25,42,112⟩,⟨146,164,193,7⟩,⟨148,161,194,7⟩] := by
  decide +kernel

theorem fail68 : excluded 68 :=
  check_eight 68 part68_0 part68_1 part68_2 part68_3 part68_4 part68_5 part68_6 part68_7 reject68

private theorem part69_0 : batch 69 (seed 69) group0 = [] := by
  decide +kernel

private theorem part69_1 : batch 69 (seed 69) group1 = [] := by
  decide +kernel

private theorem part69_2 : batch 69 (seed 69) group2 = [] := by
  decide +kernel

private theorem part69_3 : batch 69 (seed 69) group3 = [] := by
  decide +kernel

private theorem part69_4 : batch 69 (seed 69) group4 = [] := by
  decide +kernel

private theorem part69_5 : batch 69 (seed 69) group5 = [] := by
  decide +kernel

private theorem part69_6 : batch 69 (seed 69) group6 = [] := by
  decide +kernel

private theorem part69_7 : batch 69 (seed 69) group7 = [] := by
  decide +kernel

private theorem reject69 : dead 69 (seed 69) 4 [] := by
  decide +kernel

theorem fail69 : excluded 69 :=
  check_eight 69 part69_0 part69_1 part69_2 part69_3 part69_4 part69_5 part69_6 part69_7 reject69

#print axioms fail66
#print axioms fail67
#print axioms fail68
#print axioms fail69
end Bounds811.Octet
