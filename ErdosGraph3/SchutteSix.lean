import ErdosGraph3.SchutteTail
import ErdosGraph3.SchutteDepth6

/-!
# A uniform bound for Erdős problem 902 from depth 6

The constants in the chain below are integers. The decimal coefficient
in the depth estimate is an exact rational number in the reals.
-/

namespace Bounds902
open Sample
set_option maxRecDepth 45000
set_option maxHeartbeats 2500000

private def tail7721381 : List ℕ :=
  [1258665694443, 2523739522297, 5053883100678, 10114168226234,
   20234737463077, 40475875428921, 80958151104429, 161922702322630,
   323851804683119, 647710009347118, 1295426418608577, 2590859237022128,
   5181724873642349, 10363456146474956, 20726918691327464, 41453843779408552,
   82907693952323600, 165815394291659840, 331630794957344768, 663261596262739584,
   1326523198821579264]

theorem uniform_7721381 {n : ℕ} (hn : 1000000000000 ≤ n) :
    7721381 * n * 2^n ≤ 10000000 * f n := by
  refine tail_bound (k := 6) (A := 48.91599) (a := 4891599000) (d := 100000000)
    (M := 64) (c := 200000000) (q := 35) (t0 := 7000000000) (xs := tail7721381)
    (by decide) (by norm_num) ?_ (by decide +kernel) (by decide +kernel) (by omega)
  intro V _ G T cap
  exact depth6 T hn cap

#print axioms uniform_7721381

end Bounds902
