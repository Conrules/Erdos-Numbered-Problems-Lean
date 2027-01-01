import ErdosGraph3.RamseyShiftBits

/-!
# A (+1,+2) step from uniformity 7 at the first possible common threshold

The following mask is a finite witness. The checks are on all
ordered shapes of 9 leaves with positive gap, and on all ordered
shapes of 10 leaves with gap at least two. This yields the
asymmetric increment for all pairs of input sizes at least 8.
-/

noncomputable section
namespace Bounds562.Step
open Finset Bounds86 Bounds564.Cube
open scoped Classical

open Shape

variable {n k m r : ℕ} {i j : Fin n} {x y z : Word n}
  {S T L A B U W : Finset (Word n)} {D E : Finset (Fin n)}
  {p q t u v w : Shape}

variable {C V : Type} {c : Finset (Fin n) → C} {z₀ : C} {F : Shape → Option C}

variable {d : Finset V → Bool} {a : Bool} {h : Finset (Fin n) → Bool}

def mask7 : ℕ :=
  0x6800000000000000480620688006684000008080000000000000000000000002000608400000000620004820000008080068000000000006200048000000280080200000000000608040008000680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000680040280000000048062068800028000000808000000000000000000000000060000800000000006800006880006008006880000000000248006008800200600028808000060860006880800000808000800000000000000000000000000000200600400000000068000060800060680068800000000000680000688000000000200000000020200020008000200000000000000000000028000000800000000020000000000000000000800068808000800000000000000000008000000000000000000000000000000000000000000000000000

def rule7 := lookup mask7

set_option maxHeartbeats 26000000 in
theorem red7 : check rule7 7 9 1 true = true := by decide +kernel

set_option maxHeartbeats 52000000 in
theorem blue7 : check rule7 7 10 2 false = true := by decide +kernel

theorem transfer7 (x : 8 ≤ k) (y : 8 ≤ m) (g : Off (Fin n) 7 k m) :
    Off (Word n) 8 (k+1) (m+2) :=
  asymmetric_transfer (by decide) red7 blue7 x y g

theorem shift7 (x : 8 ≤ k) (y : 8 ≤ m) :
    2^(Ramsey 7 k m - 1) < Ramsey 8 (k+1) (m+2) :=
  shifted (by decide) red7 blue7 x y

#print axioms red7
#print axioms blue7
#print axioms transfer7
#print axioms shift7
end Bounds562.Step
