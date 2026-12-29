import ErdosGraph3.CubeSecantMesh

/-!
# Interpolation on a full dyadic interval

Select the nearest knots using the reciprocal of the density
excess. The inequality uses an unrounded target density.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Secant

open Bounds86.Chroma Bounds86.Shape Bounds86.Mosaic

variable {h n r : ℕ} {s x y z a b u v : ℝ}

theorem pick_level (p : 0 < x) (u : x ≤ 1/2) :
    ∃ r : ℕ, 1/4 < 2^r*x ∧ 2^r*x ≤ 1/2 := by
  have e : 1 ≤ (1/2)/x := (le_div_iff₀ p).mpr (by simpa using u)
  obtain ⟨r,a,b⟩ := exists_nat_pow_near e (show (1:ℝ) < 2 by norm_num)
  refine ⟨r,?_,(le_div_iff₀ p).mp a⟩
  rw [pow_succ] at b
  linarith only [(div_lt_iff₀ p).mp b]

theorem neighbors (p : 0 < x) (hs : s = 2^r) (l : 1/4 < s*x) (u : s*x ≤ 1/2) :
    ∃ h : ℕ, h+1 ≤ 4^r ∧ knot s (s^2+h+1) ≤ x ∧ x ≤ knot s (s^2+h) := by
  have sp : 0 < s := hs.symm ▸ (by positivity : (0:ℝ) < 2^r)
  let t := s/(2*x)-s^2
  let h := ⌊t⌋₊
  have a : 0 ≤ t := sub_nonneg.mpr ((le_div_iff₀ (by positivity : (0:ℝ) < 2*x)).mpr
    (by linarith only [mul_le_mul_of_nonneg_left u sp.le]))
  have b : (h:ℝ) ≤ t := Nat.floor_le a
  have c : t < (h:ℝ)+1 := Nat.lt_floor_add_one _
  unfold t at b c
  have e := (le_div_iff₀ (by positivity : (0:ℝ) < 2*x)).mp (le_sub_iff_add_le.mp b)
  have g := (div_lt_iff₀ (by positivity : (0:ℝ) < 2*x)).mp (sub_lt_iff_lt_add.mp c)
  refine ⟨h,Nat.succ_le_of_lt ?_,?_,?_⟩
  · have w : (h:ℝ) < s^2 := by
      apply (mul_lt_mul_iff_left₀ p).mp
      linarith only [e,mul_lt_mul_of_pos_left l sp]
    rw [hs,← Envelope.scale] at w
    exact_mod_cast w
  · rw [knot,div_le_iff₀ (by positivity)]
    linarith only [g]
  rw [knot,le_div_iff₀ (by positivity)]
  linarith only [e]

theorem full_band (p : 0 < x) (hs : s = 2^r) (l : 1/4 < s*x) (u : s*x ≤ 1/2) :
    profile (1/2+x) ≤ curve s x + (2+3/s)*x^3/(2*s^3) := by
  obtain ⟨h,z,a,b⟩ := neighbors p hs l u
  exact interpolation hs (by rw [hs]; exact one_le_pow₀ (by norm_num)) z a b

theorem coarse (p : 0 < x) (hs : s = 2^r) (l : 1/4 < s*x) (u : s*x ≤ 1/2) :
    profile (1/2+x) ≤ 2*x^2 + (9/2)*x^3 + (2+3/s)*x^3/(2*s^3) :=
  (full_band p hs l u).trans (add_le_add (cubic_gap p.le _) le_rfl)

end Secant

#print axioms Secant.pick_level
#print axioms Secant.neighbors
#print axioms Secant.full_band
#print axioms Secant.coarse
end Bounds86
