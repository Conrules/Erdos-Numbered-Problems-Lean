import ErdosGraph3.OctetRows01
import ErdosGraph3.OctetRows02
import ErdosGraph3.OctetRows03
import ErdosGraph3.OctetRows04
import ErdosGraph3.OctetRows05
import ErdosGraph3.OctetRows06
import ErdosGraph3.OctetRows07
import ErdosGraph3.OctetRows08
import ErdosGraph3.OctetRows09
import ErdosGraph3.OctetRows10
import ErdosGraph3.OctetRows11
import ErdosGraph3.OctetRows12
import ErdosGraph3.OctetRows13
import ErdosGraph3.OctetRows14
import ErdosGraph3.OctetRows15

/-!
# The full classification needed for the extension argument

Every four distinct rows receive a priority from 1 through 69.
The priority is bounded above by the numbers computed using
only the first four or five cuts.
-/

namespace Bounds811.Octet
open Finset

theorem all_heads : ∀ u ∈ sortedHeads, Passed u := by
  intro u hu
  change u ∈ [(7,7,7),(7,7,56),(7,11,21),(7,11,25),(7,11,112),(7,25,11),(7,25,42),(7,25,97),(7,25,98),(7,25,104),(7,56,7),(7,56,56),(7,56,67),(7,56,73),(7,56,88)] at hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact passed01
  · exact passed02
  · exact passed03
  · exact passed04
  · exact passed05
  · exact passed06
  · exact passed07
  · exact passed08
  · exact passed09
  · exact passed10
  · exact passed11
  · exact passed12
  · exact passed13
  · exact passed14
  · exact passed15

theorem census {V : Type*} [Fintype V] {q : Quad} (h : Occurs V q) :
    Certified V q := classify all_heads h

#print axioms all_heads
#print axioms census
end Bounds811.Octet
