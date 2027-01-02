import ErdosGraph3.StarCubicCrossSum
import ErdosGraph3.StarCubicSparse

/-!
# The cubic sign constraint at even red degree

The first trace is twice the number of vertices with
unpaired neighbours. Here the principal shift is positive,
and the resulting sign sum excludes that direction.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}


open Matrix
namespace EvenDegree

variable (h : Near G m 3)

include h

def mainOdd (m s y z : ℝ) :=
  -16*m^3*(m+1) + 8*m^2*(2*s-3*(m+1)) + 6*m*(y-9*(m+1)) + 5*(z-27*(m+1))

theorem test {t : ℝ} (o : Odd m) (l : 12 ≤ m) (ht : 0 ≤ t) (tm : t^2 = (m:ℝ)) :
    ∃ a : ℤ, Odd a ∧
      |16*(m:ℝ)^3*t*(a:ℝ) - mainOdd m (#(heavy G 2)) (second G) (third G)| * t ≤
        162*((Fintype.card V:ℝ)+3) := by
  have ev : Even (Fintype.card V) := by
    rw [h.size,add_assoc]
    exact (o.add_one.mul_right _).add (by decide)
  let p := √((m:ℝ)-3)
  have rle : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  have pv : p^2 = (m:ℝ)-3 := sq_sqrt (sub_nonneg.mpr rle)
  have pf : p^2 = (m:ℝ)-(↑(3:ℕ):ℝ) := by simpa only [Nat.cast_ofNat] using pv
  obtain ⟨c,hc,e⟩ := h.parameter pf
  have sh : (shift G c).IsHermitian := isHermitian_iff_isSymm.mpr (shift_sym G c)
  obtain ⟨a,ha,b⟩ := fine_count sh (h.shift_sq e) (by exact_mod_cast l) ht tm h.missing ev
  have eq : mixed m (shift G c) (M (gap G)) =
      poly m p 3 + mainOdd m (#(heavy G 2)) (second G) (third G) := by
    rw [mixed,shift_trace,h.shift_one,h.shift_two,shift_three h,hc,← first,h.three_first o,
      ← second,mainOdd,poly]
    push_cast
    ring
  rw [eq,h.missing_two,Nat.cast_ofNat] at b
  have ep := fine_sign (by exact_mod_cast l) ht tm pv (le_of_eq (abs_of_nonneg (by norm_num)))
  have sp : sign p = 1 := if_neg (not_lt.mpr (sqrt_nonneg _))
  rw [sp,Int.cast_one,mul_one] at ep
  refine ⟨a-1,?_,?_⟩
  · obtain ⟨k,hk⟩ := ha
    exact ⟨k-1,by omega⟩
  rw [Int.cast_sub,Int.cast_one]
  let B₀ := mainOdd m (#(heavy G 2)) (second G) (third G)
  let L := 16*(m:ℝ)^3*t
  have g : L*((a:ℝ)-1)-B₀ = (L*(a:ℝ)-(poly m p 3+B₀)) - (L-poly m p 3) := by ring
  change |L*((a:ℝ)-1)-B₀| * t ≤ _
  rw [g]
  have s := mul_le_mul_of_nonneg_right (abs_sub (L*(a:ℝ)-(poly m p 3+B₀))
    (L-poly m p 3)) ht
  unfold L B₀ at s ⊢
  linarith only [s,b,ep]

end EvenDegree
#print axioms EvenDegree.test
end Bounds552.Cubic
