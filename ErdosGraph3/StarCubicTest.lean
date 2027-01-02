import ErdosGraph3.StarCubicSpectrum
import ErdosGraph3.StarCubicThird

/-!
# An odd-integer test at offset three

Subtract the shifted principal eigenvalue and negate the sum
of the remaining signs. This gives a single odd integer and an
explicit error involving the order of the graph.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}

variable {p t s : ℝ}

def mainTerm (m Y Z : ℝ) :=
  8*m^4 + 32*m^3 + 46*m^2 + 189*m + 135 - 6*m*Y - 5*Z

lemma shift_three (h : Near G m 3) (s : ℝ) :
    (shift G s * (M (gap G) * (M (gap G) * M (gap G)))).trace =
    third G + s*(Fintype.card V : ℝ)*27 := by
  rw [shift,add_mul,Matrix.smul_mul,← Matrix.mul_assoc (J V),ones_left h.missing,
    Matrix.smul_mul,← Matrix.mul_assoc (J V),ones_left h.missing,
    Matrix.smul_mul,ones_left h.missing,trace_add,trace_smul,trace_smul,trace_smul,
    trace_smul,trace_J,third]
  simp only [smul_eq_mul,Nat.cast_ofNat]
  ring

lemma expanded (h : Frame G m) (hs : s*(Fintype.card V:ℝ) = p-(m+1)) :
    mixed m (shift G s) (M (gap G)) =
      poly m p 3 - mainTerm m (second G) (third G) := by
  rw [mixed,shift_trace,h.toNear.shift_one,h.toNear.shift_two,shift_three h.toNear,hs]
  have a := h.first_trace
  rw [first,h.size] at a
  rw [a,second,mainTerm,poly]
  push_cast
  ring

theorem obstruction (h : Frame G m) (l : 3 < m)
    (ev : Even (Fintype.card V)) (ht : 0 ≤ t) (tm : t^2 = (m:ℝ)) :
    ∃ a : ℤ, Odd a ∧
      |16*(m:ℝ)^3*t*(a:ℝ) - mainTerm m (second G) (third G)| * t ≤
        1296*((Fintype.card V:ℝ)+1) := by
  let p := √((m:ℝ)-3)
  have rle : (3:ℝ) ≤ m := by exact_mod_cast l.le
  have pv : p^2 = (m:ℝ)-3 := sq_sqrt (sub_nonneg.mpr rle)
  have pf : p^2 = (m:ℝ)-(↑(3:ℕ):ℝ) := by simpa only [Nat.cast_ofNat] using pv
  obtain ⟨c,hc,e⟩ := h.toNear.parameter pf
  have sh : (shift G c).IsHermitian := isHermitian_iff_isSymm.mpr (shift_sym G c)
  obtain ⟨a,ha,b⟩ := count sh (h.toNear.shift_sq e) rle ht tm h.missing ev
  rw [expanded h hc] at b
  have ep := sign_bound rle ht tm pv (le_of_eq (abs_of_nonneg (by norm_num)))
  have sp : sign p = 1 := if_neg (not_lt.mpr (sqrt_nonneg _))
  rw [sp,Int.cast_one,mul_one] at ep
  refine ⟨1-a,?_,?_⟩
  · obtain ⟨k,hk⟩ := ha
    exact ⟨-k,by omega⟩
  rw [Int.cast_sub,Int.cast_one]
  let W := mainTerm m (second G) (third G)
  let L := 16*(m:ℝ)^3*t
  have g : L*(1-(a:ℝ))-W = (L-poly m p 3) - (L*(a:ℝ)-(poly m p 3-W)) := by ring
  change |L*(1-(a:ℝ))-W| * t ≤ _
  rw [g]
  have s := mul_le_mul_of_nonneg_right (abs_sub (L-poly m p 3)
    (L*(a:ℝ)-(poly m p 3-W))) ht
  unfold L W at s ⊢
  linarith only [s,b,ep]
#print axioms shift_three
#print axioms expanded
#print axioms obstruction
end Bounds552.Cubic
