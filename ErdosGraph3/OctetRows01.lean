import ErdosGraph3.OctetScan

/-!
# Four-row certificates for the initial cuts (7,7,7)

The kernel checks each of the 76 candidates in the generated lists.
The zero fields request a verified relabelling. The other fields
select cells whose total frequency forces an impossible column.
-/

namespace Bounds811.Octet

set_option maxRecDepth 8192
set_option Elab.async false

private theorem test01_7 : scan (lastCuts (7,7,7) 7)
    0x0000ff010000ff0100ff00010000ff010000ff01 := by
  decide +kernel

private theorem test01_11 : scan (lastCuts (7,7,7) 11)
    0x0000ff0400ff00020000ff0800ff00010000ff010000ff0100ff00010000ff020000ff010000ff01 := by
  decide +kernel

private theorem test01_25 : scan (lastCuts (7,7,7) 25)
    0x0000ff0200ff0002ff00010000ff00020000ff016907006007046805000100ff0000ff022000ff00000400ff080000ff0004ff00000400ffff010000000004ff0000ff04000000000000ff02080000ff00ff040000ff000407700405000002ff000000000000ff0100000000000000000000ff01000100ff000001ff000001ff00ff0100 := by
  decide +kernel

private theorem test01_56 : scan (lastCuts (7,7,7) 56)
    0x0000ff01000200ff000400ff176a0202000100ffff000008ff000800000100ff000002ff00ff0200ff00000100ff0200000001ff070405380001ff0039073000000004ff00ff020000ff0100000040ffff08000039300700004000ff0000ff08000100ff000001ff000001ff00ff0100 := by
  decide +kernel

theorem passed01 : Passed (7,7,7) := by
  intro d hd
  have e : after (varied (7,7,7)) = [7,11,25,56] := by decide +kernel
  rw [e] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact ⟨_,test01_7⟩
  · exact ⟨_,test01_11⟩
  · exact ⟨_,test01_25⟩
  · exact ⟨_,test01_56⟩

#print axioms passed01
end Bounds811.Octet
