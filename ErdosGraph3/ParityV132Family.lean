import ErdosGraph3.ParityV132Rows0
import ErdosGraph3.ParityV132Rows512
import ErdosGraph3.ParityV132Rows1024
import ErdosGraph3.ParityV132Rows1536
import ErdosGraph3.ParityV132Rows2048
import ErdosGraph3.ParityV132Rows2560
import ErdosGraph3.ParityV132Rows3072
import ErdosGraph3.ParityV132Rows3584
import ErdosGraph3.ParityV132Rows4096
import ErdosGraph3.ParityV132Rows4608
import ErdosGraph3.ParityV132Rows5120
import ErdosGraph3.ParityV132Rows5632
import ErdosGraph3.ParityV132Rows6144
import ErdosGraph3.ParityV132Rows6656
import ErdosGraph3.ParityV132Rows7168
import ErdosGraph3.ParityV132Rows7680
import ErdosGraph3.ParityV132Rows8192
import ErdosGraph3.ParityV132Rows8704
import ErdosGraph3.ParityV132Rows9216
import ErdosGraph3.ParityV132Rows9728
import ErdosGraph3.ParityV132Rows10240
import ErdosGraph3.ParityV132Rows10752
import ErdosGraph3.ParityV132Rows11264
import ErdosGraph3.ParityV132Rows11776
import ErdosGraph3.ParityV132Rows12288
import ErdosGraph3.ParityV132Rows12800
import ErdosGraph3.ParityV132Rows13312
import ErdosGraph3.ParityV132Rows13824
import ErdosGraph3.ParityV132Rows14336
import ErdosGraph3.ParityV132Rows14848
import ErdosGraph3.ParityV132Rows15360
import ErdosGraph3.ParityV132Rows15872

/-!
# Seven colours as the starting point for further cover lifts

The 18 marked vertices in 7 groups and the central zone give
the recurrence n' = 2n − 10. The total of the parity records
has a single nonzero entry, at the empty word.
-/

namespace Bounds1013
namespace Parity.V132

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

theorem obstruction : Height L.face 7 :=
  Seven.complete (Seven.value (Seven.join (Seven.join (Seven.join (Seven.join (Seven.join run0 run512) (Seven.join run1024 run1536)) (Seven.join (Seven.join run2048 run2560) (Seven.join run3072 run3584))) (Seven.join (Seven.join (Seven.join run4096 run4608) (Seven.join run5120 run5632)) (Seven.join (Seven.join run6144 run6656) (Seven.join run7168 run7680)))) (Seven.join (Seven.join (Seven.join (Seven.join run8192 run8704) (Seven.join run9216 run9728)) (Seven.join (Seven.join run10240 run10752) (Seven.join run11264 run11776))) (Seven.join (Seven.join (Seven.join run12288 run12800) (Seven.join run13312 run13824)) (Seven.join (Seven.join run14336 run14848) (Seven.join run15360 run15872))))) (by decide +kernel)) empty

theorem witness : Covered 6 71 10 :=
  ⟨I,V,inferInstance,inferInstance,L,Fintype.card_fin _,by rw [marked,Fintype.card_fin],
   free,obstruction,colour,proper⟩

#print axioms obstruction
#print axioms witness
end Parity.V132

theorem liftV132_realization (t : ℕ) : Realized (6+t) (61*2^t+10) :=
  (Parity.Covered.iterate (k:=6) (s:=10) (v:=61) Parity.V132.witness t).realize

theorem liftV132_family (t : ℕ) : h3 (7+t) ≤ 61*2^t+10 := by
  rw [show 7+t = 6+t+1 by omega]
  exact (liftV132_realization t).bound

theorem eight_132 : h3 8 ≤ 132 := liftV132_family 1
theorem nine_254 : h3 9 ≤ 254 := liftV132_family 2
theorem ten_498 : h3 10 ≤ 498 := liftV132_family 3
theorem eleven_986 : h3 11 ≤ 986 := liftV132_family 4
theorem twelve_1962 : h3 12 ≤ 1962 := liftV132_family 5

#print axioms liftV132_realization
#print axioms liftV132_family
#print axioms eight_132
#print axioms nine_254
end Bounds1013

namespace Bounds1104
variable {n : ℕ}

theorem liftV132_lower (t : ℕ) (hn : 61*2^t+10 ≤ n) :
    7+t ≤ triangleFreeMaxChromatic n := by
  rw [show 7+t = 6+t+1 by omega]
  exact extend (Bounds1013.liftV132_realization t) (by omega) hn

theorem eight_from_132 (h : 132 ≤ n) : 8 ≤ triangleFreeMaxChromatic n := liftV132_lower 1 h
theorem nine_from_254 (h : 254 ≤ n) : 9 ≤ triangleFreeMaxChromatic n := liftV132_lower 2 h
theorem ten_from_498 (h : 498 ≤ n) : 10 ≤ triangleFreeMaxChromatic n := liftV132_lower 3 h

#print axioms liftV132_lower
#print axioms eight_from_132
#print axioms nine_from_254
end Bounds1104
