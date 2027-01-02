import ErdosGraph3.StarCubicShort
import ErdosGraph3.StarCubicRange
import ErdosGraph3.StarCubicCross

/-!
# The even parameters from 6 to 26

The sign imbalance must be odd but is strictly between one
and three. This gives a short spectral exclusion, including
the case of a seven-regular graph on 46 vertices.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}

lemma endpoints {a : ℤ} {t Y Z : ℝ} (i : 6 ≤ m) (j : m ≤ 26)
    (u : 0 ≤ t) (v : t^2 = (m:ℝ))
    (y : 0 ≤ Y) (w : Y ≤ 2*(((m:ℝ)+1)*m+1+3))
    (z : 0 ≤ Z) (r : Z ≤ 14*(((m:ℝ)+1)*m+1+3))
    (p : |16*(m:ℝ)^3*t*a-mainTerm m Y Z| * t ≤ slack m) :
    ¬ Odd a := by
  obtain ⟨f,g⟩ := validate i j u v
  have l : low m ≤ mainTerm m Y Z := by
    unfold low mainTerm
    linarith only [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) m),r]
  have h : mainTerm m Y Z ≤ high m := by
    unfold high mainTerm
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) y,z]
  rw [← abs_of_nonneg u,← abs_mul,abs_of_nonneg u] at p
  have e : (16*(m:ℝ)^3*t*a-mainTerm m Y Z)*t =
      16*(m:ℝ)^4*a-mainTerm m Y Z*t := by
    linear_combination 16*(m:ℝ)^3*(a:ℝ)*v
  rw [e,abs_le] at p
  have b : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have c : (1:ℝ) < a := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 16*(m:ℝ)^4 by positivity)
    linarith only [f,p.1,mul_le_mul_of_nonneg_right l u]
  have d : (a:ℝ) < 3 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 16*(m:ℝ)^4 by positivity)
    linarith only [g,p.2,mul_le_mul_of_nonneg_right h u]
  have a₁ : (1:ℤ) < a := by exact_mod_cast c
  have a₂ : a < (3:ℤ) := by exact_mod_cast d
  rintro ⟨k,o⟩
  omega

theorem lower_range (h : Frame G m) (ev : Even m) (l : 6 ≤ m) (s : m ≤ 26) : False := by
  have e : Even (Fintype.card V) := by
    rw [h.size,add_assoc]
    exact (ev.mul_left _).add (by decide : Even (1+3:ℕ))
  let t := √(m:ℝ)
  have p : 0 ≤ t := Real.sqrt_nonneg _
  have g : t^2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  obtain ⟨a,z,w⟩ := wide_test h l e p g
  have r := h.second_weak
  have i := (third_bound h.toNear).1
  have j := h.third_sharp
  rw [h.size] at w r j
  push_cast at w r j
  exact endpoints l s p g (second_nonneg G) r i j w z
#print axioms endpoints
#print axioms lower_range
end Bounds552.Cubic
