import ErdosGraph3.CubeFlagsCorner
import ErdosGraph3.CubeFlagsBound

/-!
# A supporting line strictly below the three-quarter density

For an arbitrary subgraph of the n-cube with edge density p,
let q be the fraction of complete squares. Then
  (1 − 1/n)q + p/n ≥ (11/6)p − 19/16.
The right hand side agrees with the high-density curve at 3/4
and strictly improves its continuation on (19/36,3/4).
The right derivative of that curve at 3/4 is 5/2.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open Flags

theorem erdos_86_corner_count {n : ℕ} (hn : 0 < n) {H : Graph n} (h : H ≤ cube n) :
    176*n*H.edgeSet.ncard ≤ 384*squareCount H + 96*H.edgeSet.ncard + 57*n^2*2^n := by
  have u := Flags.count Corner.represents Corner.valid hn h
  linarith only [u]

theorem erdos_86_corner {n : ℕ} (hn : 0 < n) {H : Graph n} (h : H ≤ cube n)
    {p : ℝ} (e : p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    (2:ℝ)^n * ((11/6*p-19/16)*n^2 - p*n) ≤ 8*squareCount H := by
  have u := Flags.density Corner.represents Corner.valid hn h (by omega) e
  norm_num only [Nat.cast_ofNat] at u
  linarith only [u]

theorem erdos_86_corner_band {n : ℕ} (hn : 0 < n) {H : Graph n} (h : H ≤ cube n)
    {p η : ℝ} (hp : 1/2 ≤ p) (e : p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ))
    (l : 1 ≤ η*((n:ℝ)-1)) :
    (11/6*p-19/16-η)*squareCount (cube n) ≤ (squareCount H : ℝ) := by
  apply (Dense.from_rate H).mp
  refine le_trans ?_ (erdos_86_corner hn h e)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a : p - (11/6*p-19/16) ≤ 1 := by linarith only [hp]
  linarith only [mul_le_mul_of_nonneg_right (a.trans l) (Nat.cast_nonneg (α := ℝ) n)]

theorem erdos_86_corner_strict {p : ℝ} (l : 19/36 < p) (h : p < 3/4) :
    3*p^2 - 2*p < 11/6*p - 19/16 := by
  linarith only [mul_pos (sub_pos.mpr l) (sub_pos.mpr h)]

#print axioms erdos_86_corner_count
#print axioms erdos_86_corner
#print axioms erdos_86_corner_band
#print axioms erdos_86_corner_strict
end Bounds86
