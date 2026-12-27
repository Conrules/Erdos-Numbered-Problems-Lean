import ErdosGraph3.OctetBatch

/-!
# Extension tests for priorities 51 through 55

Each test computes all admissible fifth rows in eight batches.
The final rejection checks that no four rows pass the pair tests.
-/

namespace Bounds811.Octet
open Finset

set_option Elab.async false
set_option maxRecDepth 8192

private theorem part51_0 : batch 51 (seed 51) group0 = [] := by
  decide +kernel

private theorem part51_1 : batch 51 (seed 51) group1 = [⟨25,44,35,22⟩] := by
  decide +kernel

private theorem part51_2 : batch 51 (seed 51) group2 = [] := by
  decide +kernel

private theorem part51_3 : batch 51 (seed 51) group3 = [⟨70,131,140,73⟩] := by
  decide +kernel

private theorem part51_4 : batch 51 (seed 51) group4 = [] := by
  decide +kernel

private theorem part51_5 : batch 51 (seed 51) group5 = [⟨134,67,76,137⟩] := by
  decide +kernel

private theorem part51_6 : batch 51 (seed 51) group6 = [] := by
  decide +kernel

private theorem part51_7 : batch 51 (seed 51) group7 = [] := by
  decide +kernel

private theorem reject51 : dead 51 (seed 51) 4 [⟨25,44,35,22⟩,⟨70,131,140,73⟩,⟨134,67,76,137⟩] := by
  decide +kernel

theorem fail51 : excluded 51 :=
  check_eight 51 part51_0 part51_1 part51_2 part51_3 part51_4 part51_5 part51_6 part51_7 reject51

private theorem part52_0 : batch 52 (seed 52) group0 = [⟨22,52,19,81⟩] := by
  decide +kernel

private theorem part52_1 : batch 52 (seed 52) group1 = [] := by
  decide +kernel

private theorem part52_2 : batch 52 (seed 52) group2 = [⟨49,35,44,38⟩] := by
  decide +kernel

private theorem part52_3 : batch 52 (seed 52) group3 = [] := by
  decide +kernel

private theorem part52_4 : batch 52 (seed 52) group4 = [] := by
  decide +kernel

private theorem part52_5 : batch 52 (seed 52) group5 = [] := by
  decide +kernel

private theorem part52_6 : batch 52 (seed 52) group6 = [] := by
  decide +kernel

private theorem part52_7 : batch 52 (seed 52) group7 = [] := by
  decide +kernel

private theorem reject52 : dead 52 (seed 52) 4 [⟨22,52,19,81⟩,⟨49,35,44,38⟩] := by
  decide +kernel

theorem fail52 : excluded 52 :=
  check_eight 52 part52_0 part52_1 part52_2 part52_3 part52_4 part52_5 part52_6 part52_7 reject52

private theorem part53_0 : batch 53 (seed 53) group0 = [] := by
  decide +kernel

private theorem part53_1 : batch 53 (seed 53) group1 = [] := by
  decide +kernel

private theorem part53_2 : batch 53 (seed 53) group2 = [] := by
  decide +kernel

private theorem part53_3 : batch 53 (seed 53) group3 = [] := by
  decide +kernel

private theorem part53_4 : batch 53 (seed 53) group4 = [] := by
  decide +kernel

private theorem part53_5 : batch 53 (seed 53) group5 = [] := by
  decide +kernel

private theorem part53_6 : batch 53 (seed 53) group6 = [] := by
  decide +kernel

private theorem part53_7 : batch 53 (seed 53) group7 = [] := by
  decide +kernel

private theorem reject53 : dead 53 (seed 53) 4 [] := by
  decide +kernel

theorem fail53 : excluded 53 :=
  check_eight 53 part53_0 part53_1 part53_2 part53_3 part53_4 part53_5 part53_6 part53_7 reject53

private theorem part54_0 : batch 54 (seed 54) group0 = [] := by
  decide +kernel

private theorem part54_1 : batch 54 (seed 54) group1 = [⟨37,41,76,67⟩] := by
  decide +kernel

private theorem part54_2 : batch 54 (seed 54) group2 = [⟨50,25,37,7⟩] := by
  decide +kernel

private theorem part54_3 : batch 54 (seed 54) group3 = [⟨76,25,37,7⟩] := by
  decide +kernel

private theorem part54_4 : batch 54 (seed 54) group4 = [] := by
  decide +kernel

private theorem part54_5 : batch 54 (seed 54) group5 = [] := by
  decide +kernel

private theorem part54_6 : batch 54 (seed 54) group6 = [] := by
  decide +kernel

private theorem part54_7 : batch 54 (seed 54) group7 = [] := by
  decide +kernel

private theorem reject54 : dead 54 (seed 54) 4 [⟨37,41,76,67⟩,⟨50,25,37,7⟩,⟨76,25,37,7⟩] := by
  decide +kernel

theorem fail54 : excluded 54 :=
  check_eight 54 part54_0 part54_1 part54_2 part54_3 part54_4 part54_5 part54_6 part54_7 reject54

private theorem part55_0 : batch 55 (seed 55) group0 = [] := by
  decide +kernel

private theorem part55_1 : batch 55 (seed 55) group1 = [] := by
  decide +kernel

private theorem part55_2 : batch 55 (seed 55) group2 = [] := by
  decide +kernel

private theorem part55_3 : batch 55 (seed 55) group3 = [] := by
  decide +kernel

private theorem part55_4 : batch 55 (seed 55) group4 = [] := by
  decide +kernel

private theorem part55_5 : batch 55 (seed 55) group5 = [] := by
  decide +kernel

private theorem part55_6 : batch 55 (seed 55) group6 = [] := by
  decide +kernel

private theorem part55_7 : batch 55 (seed 55) group7 = [] := by
  decide +kernel

private theorem reject55 : dead 55 (seed 55) 4 [] := by
  decide +kernel

theorem fail55 : excluded 55 :=
  check_eight 55 part55_0 part55_1 part55_2 part55_3 part55_4 part55_5 part55_6 part55_7 reject55

#print axioms fail51
#print axioms fail52
#print axioms fail53
#print axioms fail54
#print axioms fail55
end Bounds811.Octet
