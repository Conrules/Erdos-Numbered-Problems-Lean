import ErdosGraph3.LatinCompute
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Seven rows are insufficient

In this Latin square every rainbow two-by-four rectangle uses
the eighth row. For each pair among the other rows we exhibit a
set of three labels whose membership agrees in every column.
Thus any selection of columns covers an even number of positions
from this three-set.
-/

namespace Bounds811.Latin.Example
open Finset

private def row : I → ℕ
  | 0 => 0x76543210
  | 1 => 0x37654021
  | 2 => 0x41067532
  | 3 => 0x63270154
  | 4 => 0x04321675
  | 5 => 0x15732406
  | 6 => 0x52106347
  | 7 => 0x20415763

def table (i j : I) : I := ⟨digit (row i) j % 8, by omega⟩

private def flags : I → ℕ
  | 0 => 0x004c1c5426250707
  | 1 => 0x0029154913610707
  | 2 => 0x003832642a076125
  | 3 => 0x000e5243072a1326
  | 4 => 0x004a700743644954
  | 5 => 0x001907705232151c
  | 6 => 0x0007194a0e38294c
  | 7 => 0x0700000000000000

private def flag (i j x : I) : ℕ := (flags i >>> (8*j.val+x.val)) % 2

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

theorem latin : Square table := by
  unfold Square Function.Injective
  decide +kernel

private theorem certificate : ∀ i j : I, i.val < 7 → j.val < 7 →
    (∑ x, flag i j x) = 3 ∧ ∀ z, flag i j (table i z) = flag i j (table j z) := by
  decide +kernel

theorem needs_eighth {i j : I} {f : J → I} (h : Rectangle table i j f) :
    i = 7 ∨ j = 7 := by
  by_contra e
  have small : ∀ k : I, k ≠ 7 → k.val < 7 := by decide
  obtain ⟨cnt,same⟩ := certificate i j (small i (fun h => e (Or.inl h)))
    (small j (fun h => e (Or.inr h)))
  have bij : Function.Bijective (paint table i j f) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨h,by decide⟩
  let u := Equiv.ofBijective _ bij
  have a := Equiv.sum_comp u (flag i j)
  rw [cnt,Fintype.sum_prod_type] at a
  have pair (z : J) : (∑ b : Bool, flag i j (u (z,b))) =
      2 * flag i j (table j (f z)) := by
    rw [Fintype.sum_bool]
    change flag i j (table i (f z)) + flag i j (table j (f z)) = _
    rw [same,two_mul]
  simp only [pair,← mul_sum] at a
  omega

#print axioms latin
#print axioms needs_eighth
end Bounds811.Latin.Example
