import ErdosGraph3.SchutteCyclic

/-!
# Known small values and an upper bound for Erdős 902

The displayed masks use the nonzero quadratic residues modulo 3, 7, 19 and 67.
Their tournament and common predecessor properties are checked directly.
No property of quadratic residues is needed for the proofs.
-/

namespace Bounds902

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem f_one : f 1 = 3 := by
  refine le_antisymm (Nat.sInf_le (s := {N | Admits 1 N}) ?_) ?_
  · exact cyclic_S (P := 2) (B := 18) (k := 0)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · obtain ⟨G, T⟩ := realizes 1
    simpa using (T.double (Nat.zero_le 1) (T.one (le_refl 1))).zero

theorem f_two : f 2 = 7 := by
  refine le_antisymm (Nat.sInf_le (s := {N | Admits 2 N}) ?_) ?_
  · exact cyclic_S (P := 22) (B := 2838) (k := 1)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · have h := szekeres 1
    change 7 ≤ f (1+1)
    omega

theorem f_three : f 3 = 19 := by
  refine le_antisymm (Nat.sInf_le (s := {N | Admits 3 N}) ?_) ?_
  · exact cyclic_S (P := 199410) (B := 104548469490) (k := 2)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · have h := szekeres 2
    change 19 ≤ f (2+1)
    omega

theorem f_four_le : f 4 ≤ 67 := by
  apply Nat.sInf_le (s := {N | Admits 4 N})
  exact cyclic_S (P := 61808106872519771730)
    (B := 9121266633262885662853708637376300697170) (k := 3)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

#print axioms f_one
#print axioms f_two
#print axioms f_three
#print axioms f_four_le

end Bounds902
