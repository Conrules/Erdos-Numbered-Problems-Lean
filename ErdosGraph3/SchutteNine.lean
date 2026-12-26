import ErdosGraph3.SchutteTail
import ErdosGraph3.SchutteDepth9

/-!
# A uniform bound for Erdős problem 902 from depth 9

The constants in the chain below are integers. The decimal coefficient
in the depth estimate is an exact rational number in the reals.
-/

namespace Bounds902
open Sample
set_option maxRecDepth 45000
set_option maxHeartbeats 2500000

private def tail77215008 : List ℕ :=
  [10114324968846, 20235050948285, 40476502399329, 80959405045241,
   161925210204251, 323856820446360, 647720040873599, 1295446481661538,
   2590899363128047, 5181805125854181, 10363616650898608, 20727239700174744,
   41454485797103056, 82908977987712512, 165817962362437440, 331635931098899520,
   663271868545848320, 1326543743387795200, 2653087492967787520, 5306174991919968256,
   10612349989408722944, 21224699983555022848]

theorem uniform_77215008 {n : ℕ} (hn : 1000000000000 ≤ n) :
    77215008 * n * 2^n ≤ 100000000 * f n := by
  refine tail_bound (k := 9) (A := 394.84074) (a := 39484074000) (d := 100000000)
    (M := 64) (c := 200000000) (q := 35) (t0 := 7000000000) (xs := tail77215008)
    (by decide) (by norm_num) ?_ (by decide +kernel) (by decide +kernel) (by omega)
  intro V _ G T cap
  exact depth9 T hn cap

#print axioms uniform_77215008

end Bounds902
