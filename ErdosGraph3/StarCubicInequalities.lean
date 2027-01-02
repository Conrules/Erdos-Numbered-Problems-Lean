import ErdosGraph3.StarCubicRefined
import ErdosGraph3.StarCubicInterval

/-!
# Explicit inequalities at 30 and 92

First locate 4a² within six units. As the second and third
mixed trace estimates improve, this window narrows until it
contains no even integer.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {m t a Y Z : ℝ}

def Test (m a t Y Z : ℝ) : Prop :=
  |err m a t Y Z| * t ≤ 162*((m+1)*m+1+3+3)

lemma delta (e : t^2 = m) : (2*t*a-m)^2 + 2*m*(2*t*a-m) = m*(4*a^2-m) := by
  linear_combination 4*a^2*e

lemma clean30 (l : 30 ≤ m) (p : 0 ≤ t) (e : t^2 = m) (q : Test m a t Y Z) :
    |err m a t Y Z| ≤ 34*m^2 := by
  have b : 5 ≤ t := by nlinarith
  apply le_of_mul_le_mul_right _ (show 0 < t by linarith)
  unfold Test at q
  linarith only [q,l,mul_le_mul_of_nonneg_left b (sq_nonneg m),
    mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ m by linarith)]

lemma clean92 (l : 92 ≤ m) (p : 0 ≤ t) (e : t^2 = m) (q : Test m a t Y Z) :
    |err m a t Y Z| ≤ 35/2*m^2 := by
  have b : 19/2 ≤ t := by nlinarith
  apply le_of_mul_le_mul_right _ (show 0 < t by linarith)
  unfold Test at q
  linarith only [q,l,mul_le_mul_of_nonneg_left b (sq_nonneg m),
    mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ m by linarith)]

lemma rough (l : 30 ≤ m) (e : t^2 = m) (q : |err m a t Y Z| ≤ 34*m^2)
    (yl : 0 ≤ Y) (y : Y ≤ 2*((m+1)*m+1+3))
    (zl : 0 ≤ Z) (z : Z ≤ 14*((m+1)*m+1+3)) :
    m+4 < 4*a^2 ∧ 4*a^2 < m+10 := by
  have p : 0 < m := by linarith
  have r := mul_nonneg (sub_nonneg.mpr l) p.le
  have s := mul_nonneg (sub_nonneg.mpr l) (sq_nonneg m)
  unfold err mainTerm at q
  obtain ⟨u,v⟩ := abs_le.mp q
  have f : 2 < 2*t*a-m := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ m^3 by positivity)
    linarith only [u,mul_le_mul_of_nonneg_left y p.le,z,l,r,s]
  have g : 2*(2*t*a-m) < 9 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ m^3 by positivity)
    linarith only [v,mul_nonneg p.le yl,zl,l,r,s]
  constructor
  · apply lt_of_mul_lt_mul_left _ p.le
    linarith only [delta (a := a) e,mul_lt_mul_of_pos_left f p,sq_nonneg (2*t*a-m)]
  apply lt_of_mul_lt_mul_left _ p.le
  have b : (2*t*a-m)^2 < 21 := by nlinarith only [f,g]
  linarith only [delta (a := a) e,mul_lt_mul_of_pos_left g p,b,l]

lemma improve (l : 30 ≤ m) (e : t^2 = m) (q : |err m a t Y Z| ≤ 34*m^2)
    (y : Y ≤ 8*(m+1)) (z : Z ≤ 14*((m+1)*m+1+3)) :
    m+6 < 4*a^2 := by
  have p : 0 < m := by linarith
  have r := mul_nonneg (sub_nonneg.mpr l) p.le
  have s := mul_nonneg (sub_nonneg.mpr l) (sq_nonneg m)
  unfold err mainTerm at q
  have f : 3 < 2*t*a-m := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ m^3 by positivity)
    linarith only [(abs_le.mp q).1,mul_le_mul_of_nonneg_left y p.le,z,l,r,s]
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [delta (a := a) e,mul_lt_mul_of_pos_left f p,sq_nonneg (2*t*a-m)]

lemma best (l : 92 ≤ m) (e : t^2 = m) (q : |err m a t Y Z| ≤ 35/2*m^2)
    (y : 5*Y ≤ 16*m) (z : Z ≤ 14*((m+1)*m+1+3)) :
    m+8 < 4*a^2 := by
  have p : 0 < m := by linarith
  let x := 2*t*a-m
  have r : 32*m-61 ≤ 8*m*x := by
    unfold err mainTerm at q
    unfold x
    apply le_of_mul_le_mul_left _ (show 0 < m^2 by positivity)
    linarith only [(abs_le.mp q).1,mul_le_mul_of_nonneg_left y p.le,z,l,sq_nonneg m]
  have b : 391 ≤ 100*x := by
    apply le_of_mul_le_mul_left _ p
    linarith only [r,l]
  have g : x^2 + 2*m*x = m*(4*a^2-m) := by
    unfold x
    linear_combination 4*a^2*e
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [g,r,sq_nonneg (100*x-391),b]
#print axioms clean30
#print axioms clean92
#print axioms rough
#print axioms improve
#print axioms best
end Bounds552.Cubic
