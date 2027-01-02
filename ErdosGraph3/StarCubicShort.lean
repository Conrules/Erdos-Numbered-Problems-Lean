import ErdosGraph3.StarCubicWide
import ErdosGraph3.StarCubicTest

/-!
# An integral exclusion test for small even m

This version covers all even m starting with six. The weaker
constant still suffices to trap the odd integer on both sides
of the first two crossings.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {B D U : Matrix V V ℝ}
  {m t : ℝ} {f g : V → ℝ}

theorem wide_count {H : SimpleGraph V} [DecidableRel H.Adj]
    (b : B.IsHermitian) (e : B*B+M H = m • (1 : Matrix V V ℝ))
    (hp : 6 ≤ m) (ht : 0 ≤ t) (tm : t^2 = m)
    (reg : ∀ x, H.degree x = 3) (ev : Even (Fintype.card V)) :
    ∃ a : ℤ, Even a ∧
      |16*m^3*t*(a : ℝ) - mixed m B (M H)| * t ≤ 72 * (M H * M H).trace := by
  obtain ⟨U,f,y,u,v⟩ := eigenbasis b
  let g := fun j => m - (f j)^2
  have w : Acts (M H) U g := y.partner e
  have bound (i : V) : |g i| ≤ 3 := by
    simpa only [Nat.cast_ofNat] using radius reg (column_ne v i) (w i)
  refine ⟨∑ i, sign (f i),even_signs f ev,?_⟩
  rw [Int.cast_sum,mixed_eq y w u v,(w.mul w).trace u v,mul_sum,← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) ht).trans
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have r : (f i)^2 = m - g i := by unfold g; ring
  simpa only [pow_two] using wide_sign hp ht tm r (bound i)

variable {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {n : ℕ} {x y z a b c d e : W}

theorem wide_test (h : Frame G n) (l : 6 ≤ n)
    (ev : Even (Fintype.card W)) (ht : 0 ≤ t) (tm : t^2 = (n:ℝ)) :
    ∃ a : ℤ, Odd a ∧
      |16*(n:ℝ)^3*t*(a:ℝ) - mainTerm n (second G) (third G)| * t ≤
        216*((Fintype.card W:ℝ)+3) := by
  let p := √((n:ℝ)-3)
  have rle : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have pv : p^2 = (n:ℝ)-3 := sq_sqrt (sub_nonneg.mpr rle)
  have pf : p^2 = (n:ℝ)-(↑(3:ℕ):ℝ) := by simpa only [Nat.cast_ofNat] using pv
  obtain ⟨c,hc,e⟩ := h.toNear.parameter pf
  have sh : (shift G c).IsHermitian := isHermitian_iff_isSymm.mpr (shift_sym G c)
  obtain ⟨a,ha,b⟩ := wide_count sh (h.toNear.shift_sq e) (by exact_mod_cast l) ht tm h.missing ev
  rw [expanded h hc,h.toNear.missing_two,Nat.cast_ofNat] at b
  have ep := wide_sign (by exact_mod_cast l) ht tm pv (le_of_eq (abs_of_nonneg (by norm_num)))
  have sp : sign p = 1 := if_neg (not_lt.mpr (sqrt_nonneg _))
  rw [sp,Int.cast_one,mul_one] at ep
  refine ⟨1-a,?_,?_⟩
  · obtain ⟨k,hk⟩ := ha
    exact ⟨-k,by omega⟩
  rw [Int.cast_sub,Int.cast_one]
  let B₀ := mainTerm n (second G) (third G)
  let L := 16*(n:ℝ)^3*t
  have g : L*(1-(a:ℝ))-B₀ = (L-poly n p 3) - (L*(a:ℝ)-(poly n p 3-B₀)) := by ring
  change |L*(1-(a:ℝ))-B₀| * t ≤ _
  rw [g]
  have s := mul_le_mul_of_nonneg_right (abs_sub (L-poly n p 3)
    (L*(a:ℝ)-(poly n p 3-B₀))) ht
  unfold L B₀ at s ⊢
  linarith only [s,b,ep]
#print axioms wide_count
#print axioms wide_test
end Bounds552.Cubic
