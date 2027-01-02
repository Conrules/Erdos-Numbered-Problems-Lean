import ErdosGraph3.StarCubicPositive
import ErdosGraph3.StarCubicForced

/-!
# Every nonnegative trace in the iteration tends to zero

The sign sum of −4 exactly cancels the constant
direction adjustment of −16 times the reciprocal of four.
The remaining error is bounded by a geometric sequence.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem trace_upper (h : Near G 19 3) (n : ℕ) :
    (M G * Pₙ (M (gap G)) n).trace ≤ 400*(1/2:ℝ)^(2^n) := by
  obtain ⟨c,v,r⟩ := h.parameter (p := 4) (by norm_num)
  have s : c*(Fintype.card V:ℝ) = -16 := by norm_num at v; exact v
  have sh : (shift G c).IsHermitian := isHermitian_iff_isSymm.mpr (shift_sym G c)
  obtain ⟨U,f,b,u,w⟩ := eigenbasis sh
  let g := fun j => 19 - (f j)^2
  have e := h.shift_sq r
  rw [Nat.cast_ofNat] at e
  have a : Acts (M (gap G)) U g := b.partner e
  have z := sum_sign h s b a u w
  have p : Realizes U g (fun t => t) (M (gap G)) := by
    refine ⟨a,?_,?_⟩
    · rw [ones_left h.missing,Nat.cast_ofNat]
    intro i j
    simp only [M,adjMatrix_apply]
    split <;> norm_num
  have y := (realize p n).2
  have bd (i : V) : f i * step (g i) n ≤ (sign (f i):ℝ) + (1/2:ℝ)^(2^n) := by
    have l : |g i| ≤ 3 := by
      simpa only [Nat.cast_ofNat] using radius h.missing (column_ne w i) (a i)
    have eq : (f i)^2 = 19-g i := by unfold g; ring
    linarith only [(abs_le.mp (uniform l eq n)).1]
  have t := sum_le_sum (s := univ) fun i _ => bd i
  rw [← (b.mul y.acts).trace u w,sum_add_distrib,← Int.cast_sum,z,sum_const,
    nsmul_eq_mul,card_univ,shift,add_mul,Matrix.smul_mul,y.const,trace_add,
    trace_smul,trace_smul,trace_J,smul_eq_mul,smul_eq_mul] at t
  have k := (abs_le.mp (uniform (x := 4) (z := 3) (by norm_num) (by norm_num) n)).1
  rw [sign,if_neg (by norm_num : ¬ (4:ℝ) < 0),Int.cast_one] at k
  have sz : Fintype.card V = 384 := h.size
  rw [sz,Nat.cast_ofNat] at s t
  simp only [Int.cast_neg,Int.cast_ofNat] at t
  rw [mul_comm (step 3 n),← mul_assoc c,s] at t
  linarith only [t,k,pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (2^n)]
end Lift
#print axioms Lift.trace_upper
end Bounds552.Cubic
