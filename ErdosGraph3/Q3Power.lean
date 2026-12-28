import ErdosGraph3.Q3Sum

/-!
# Balancing the estimates for paths

Take w = 32s² when the two parts have order at most s⁵. If the edge
count exceeds 256s⁸ then both lower-order terms in the upper estimate
are bounded by the square of the edge count.
-/

noncomputable section
namespace Bounds567.Cube
open Finset Real
open scoped Classical

variable {a b e s P : ℝ}

lemma cubic_link (ha : a ≤ s^5) (hb : b ≤ s^5) (nb : 0 ≤ b)
    (hs : 1 ≤ s) (hp : 0 ≤ P)
    (many : e^3 ≤ 128*a*b*P)
    (few : P * (32*s^2) ≤ 16 * ((a+b)*e*(32*s^2) + a*b*(32*s^2)^3 + e^2)) :
    e ≤ 256*s^8 := by
  have sp : 0 < s := by linarith
  by_contra! bad
  have ep : 0 < e := by linarith [pow_pos sp 8]
  have ab : a*b ≤ s^10 :=
    (mul_le_mul ha hb nb (pow_pos sp 5).le).trans_eq (by ring)
  have t : (a+b)*e*(32*s^2) ≤ e^2 := by
    have h : (a+b)*(32*s^2) ≤ e := by
      linarith only [mul_le_mul_of_nonneg_right (add_le_add ha hb) (sq_nonneg s),
        pow_le_pow_right₀ hs (by decide : 7 ≤ 8),bad,pow_pos sp 8]
    linarith only [mul_le_mul_of_nonneg_right h ep.le]
  have u : a*b*(32*s^2)^3 ≤ e^2 := by
    have h := pow_le_pow_left₀ (by positivity) bad.le 2
    linarith only [mul_le_mul_of_nonneg_right ab (pow_pos sp 6).le,h,pow_pos sp 16]
  have f : P*(32*s^2) ≤ 48*e^2 := by linarith only [few,t,u]
  have g : e^3 ≤ 128*s^10*P := by linarith only [many,mul_le_mul_of_nonneg_right ab hp]
  have z : e ≤ 192*s^8 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < s^2*e^2)
    linarith only [mul_le_mul_of_nonneg_right g (sq_nonneg s),
      mul_le_mul_of_nonneg_left f (pow_pos sp 10).le]
  linarith only [bad,z,pow_pos sp 8]

open SimpleGraph
variable {V : Type*} {A B : Finset V} {G : SimpleGraph V}

theorem cube_cut (dis : Disjoint A B) (no : ¬ Q3 ⊑ G) (hs : 1 ≤ s)
    (ha : (#A:ℝ) ≤ s^5) (hb : (#B:ℝ) ≤ s^5) :
    (#(grid G.Adj A B):ℝ) ≤ 256*s^8 := by
  have larger : 8*s^5 ≤ 256*s^8 := by
    linarith [pow_le_pow_right₀ hs (by decide : 5 ≤ 8),one_le_pow₀ hs (n := 8)]
  by_cases a : 8 * #A ≤ #(grid G.Adj A B)
  · by_cases b : 8 * #B ≤ #(grid G.Adj A B)
    · apply cubic_link ha hb (Nat.cast_nonneg _) hs
        (Nat.cast_nonneg (paths G.Adj A B)) _ (path_upper dis no (by positivity))
      exact_mod_cast path_lower a b
    · have k : (#(grid G.Adj A B):ℝ) < 8*(#B:ℝ) := by exact_mod_cast lt_of_not_ge b
      linarith
  · have k : (#(grid G.Adj A B):ℝ) < 8*(#A:ℝ) := by exact_mod_cast lt_of_not_ge a
    linarith

#print axioms cubic_link
#print axioms cube_cut
end Bounds567.Cube
