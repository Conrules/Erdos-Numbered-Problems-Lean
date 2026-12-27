import ErdosGraph3.ParityV132Page0
import ErdosGraph3.ParityV132Page1
import ErdosGraph3.ParityV132Page2
import ErdosGraph3.ParityV132Page3

/-!
# Word dictionary for the seven-colour obstruction

There are 58457 entries and 16269 equations. Each dictionary
entry uses six digits of eight bits. Index zero is the empty word.
-/

namespace Bounds1013.Parity.V132

set_option maxRecDepth 30000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 65536
set_option Elab.async false

def page (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => page0 (i%16)
  | 1 => page1 (i%16)
  | 2 => page2 (i%16)
  | 3 => page3 (i%16)
  | _ => 0

def table (i : ℕ) : Word V :=
  Seven.unpack 71 6 ((page (i/1024)) >>> (48*(i%1024)))

theorem empty : table 0 = [] := by decide +kernel

end Bounds1013.Parity.V132
