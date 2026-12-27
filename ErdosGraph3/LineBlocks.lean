import ErdosGraph3.LineLongGraph
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Find

/-!
# Choosing the block size for Erdős #934

The coefficient in h_blocks is 3/(2(1+L/(15·16^j))), where
j = ⌊t/2⌋ and L is the greatest integer with L(5+⌈log₂ L⌉) ≤ j.
For t ≥ 10 it is a strict improvement on the coefficient
3/(2(1+1/(400·4^(t-1)))) in the walk estimate cited in LineLongGraph.
The factor in the denominator saving grows without bound.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

def width (L : ℕ) := 5 + Nat.clog 2 L
def blocks (j : ℕ) := Nat.findGreatest (fun L => L*width L ≤ j) j

theorem width_power (L : ℕ) : 32*L ≤ 2^width L := by
  rw [width,pow_add,show (2:ℕ)^5 = 32 by norm_num]
  exact Nat.mul_le_mul_left 32 (Nat.le_pow_clog (by decide) L)

theorem block_max {L j : ℕ} (h : L*width L ≤ j) : L ≤ blocks j := by
  have a := (Nat.le_mul_of_pos_right L (show 0 < width L by unfold width; omega)).trans h
  exact Nat.le_findGreatest (P := fun t => t*width t ≤ j) a h

theorem block_size (j : ℕ) : j/(5+Nat.clog 2 j) ≤ blocks j := by
  let m := j/width j
  have h : m ≤ j := Nat.div_le_self _ _
  have a : width m ≤ width j := Nat.add_le_add_left (Nat.clog_mono_right 2 h) 5
  exact block_max ((Nat.mul_le_mul_left m a).trans (Nat.div_mul_le_self j (width j)))

theorem blocks_growth {j : ℕ} (hj : 5 ≤ j) :
    Growth j (blocks j) (width (blocks j)) := by
  have h : 1*width 1 ≤ j := by simpa only [width,Nat.clog_one_right,add_zero,one_mul] using hj
  exact ⟨hj,block_max h,Nat.findGreatest_spec (P := fun L => L*width L ≤ j)
    (show 1 ≤ j by omega) h,width_power _⟩

theorem h_blocks {t : ℕ} (ht : 10 ≤ t) (d : ℕ) (hd : 0 < d) :
    h t d ≤ threshold t d (blocks (t/2)) :=
  h_long (blocks_growth (by omega)) d hd

theorem h_with_block {t L : ℕ} (ht : 10 ≤ t) (hl : 0 < L) (fit : L*width L ≤ t/2)
    (d : ℕ) (hd : 0 < d) :
    h t d ≤ threshold t d L :=
  h_long (b := width L) ⟨by omega,hl,fit,width_power L⟩ d hd

theorem saving_factor {t L : ℕ} (ht : 1 ≤ t) :
    ((20:ℝ)*L/3)*(1/(400*4^(t-1))) ≤ (L:ℝ)/(15*16^(t/2)) := by
  have a : (16:ℝ)^(t/2) ≤ 4*4^(t-1) := by
    rw [show (16:ℝ) = 4^2 by norm_num,← pow_mul,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) L)]

theorem block_examples :
    blocks 5 = 1 ∧ blocks 12 = 2 ∧ blocks 21 = 3 ∧ blocks 28 = 4 ∧
      blocks 40 = 5 ∧ blocks 64 = 8 := by decide

#print axioms block_max
#print axioms block_size
#print axioms blocks_growth
#print axioms h_blocks
#print axioms h_with_block
#print axioms saving_factor
#print axioms block_examples
end Bounds934
