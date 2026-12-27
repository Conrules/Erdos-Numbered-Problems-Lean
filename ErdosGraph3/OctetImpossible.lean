import ErdosGraph3.OctetCensus
import ErdosGraph3.OctetReject01
import ErdosGraph3.OctetReject02
import ErdosGraph3.OctetReject03
import ErdosGraph3.OctetReject04
import ErdosGraph3.OctetReject05
import ErdosGraph3.OctetReject06
import ErdosGraph3.OctetReject07
import ErdosGraph3.OctetReject08
import ErdosGraph3.OctetReject09
import ErdosGraph3.OctetReject10
import ErdosGraph3.OctetReject11
import ErdosGraph3.OctetReject12
import ErdosGraph3.OctetReject13
import ErdosGraph3.OctetReject14
import Mathlib.Tactic.IntervalCases

/-!
# No frame on eight rows

Each possible starting face has a priority. In any hypothetical
frame choose the least priority realized after all admissible
reorderings. The check at this priority rules out its extension
to eight rows. This only uses distinct entries in each column,
the cut conditions and the strict one-ninth frequency bound.
-/

namespace Bounds811.Octet
open Finset

theorem all_exclusions (r : ℕ) (h : 1 ≤ r ∧ r ≤ 69) : excluded r := by
  obtain ⟨h₁,h₂⟩ := h
  interval_cases r
  · exact fail1
  · exact fail2
  · exact fail3
  · exact fail4
  · exact fail5
  · exact fail6
  · exact fail7
  · exact fail8
  · exact fail9
  · exact fail10
  · exact fail11
  · exact fail12
  · exact fail13
  · exact fail14
  · exact fail15
  · exact fail16
  · exact fail17
  · exact fail18
  · exact fail19
  · exact fail20
  · exact fail21
  · exact fail22
  · exact fail23
  · exact fail24
  · exact fail25
  · exact fail26
  · exact fail27
  · exact fail28
  · exact fail29
  · exact fail30
  · exact fail31
  · exact fail32
  · exact fail33
  · exact fail34
  · exact fail35
  · exact fail36
  · exact fail37
  · exact fail38
  · exact fail39
  · exact fail40
  · exact fail41
  · exact fail42
  · exact fail43
  · exact fail44
  · exact fail45
  · exact fail46
  · exact fail47
  · exact fail48
  · exact fail49
  · exact fail50
  · exact fail51
  · exact fail52
  · exact fail53
  · exact fail54
  · exact fail55
  · exact fail56
  · exact fail57
  · exact fail58
  · exact fail59
  · exact fail60
  · exact fail61
  · exact fail62
  · exact fail63
  · exact fail64
  · exact fail65
  · exact fail66
  · exact fail67
  · exact fail68
  · exact fail69

theorem impossible {V : Type*} [Fintype V] (F : Frame V) : False :=
  no_frame (fun _ h => census h) all_exclusions F

#print axioms all_exclusions
#print axioms impossible
end Bounds811.Octet
