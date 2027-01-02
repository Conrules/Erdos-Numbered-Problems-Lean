import ErdosGraph3.StarCubicFine

/-!
# An interval certificate tailored to m=4

Use a cubic in the defect eigenvalue and a quadratic
majorant for its sign error. On each interval the desired
difference is a homogeneous polynomial with nonnegative
coefficients in the two distances to the endpoints.
The displayed identities check all real points at once.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

def soft (z : ℝ) := 55+77*z+48*z^2

def approx4 (x z : ℝ) := x*(5005+667*z+166*z^2+30*z^3)

private lemma left1 {x : ℝ} (l : 20 ≤ 20*x) (u : 20*x ≤ 43) :
    0 ≤ soft (4-x^2) + (approx4 x (4-x^2)-10000) := by
  have a := sub_nonneg.mpr l
  have b := sub_nonneg.mpr u
  let v := 20*x-20
  let w := 43-20*x
  have e : ((23*20:ℝ)^7)*(soft (4-x^2) + (approx4 x (4-x^2)-10000)) =
      35840000000*w^7 +
      5600128000000*v^1*w^6 +
      22948633600000*v^2*w^5 +
      33878126240000*v^3*w^4 +
      20418978144000*v^4*w^3 +
      3957481123200*v^5*w^2 +
      155502040600*v^6*w^1 +
      21073657990*v^7 := by
    unfold soft approx4 v w
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < (23*20:ℝ)^7)
  rw [e]
  have : 0 ≤ v := a
  have : 0 ≤ w := b
  positivity

private lemma left2 {x : ℝ} (l : 43 ≤ 20*x) (u : 20*x ≤ 53) :
    0 ≤ soft (4-x^2) + (approx4 x (4-x^2)-10000) := by
  have a := sub_nonneg.mpr l
  have b := sub_nonneg.mpr u
  let v := 20*x-43
  let w := 53-20*x
  have e : ((10*20:ℝ)^7)*(soft (4-x^2) + (approx4 x (4-x^2)-10000)) =
      21073657990*w^7 +
      144043243030*v^1*w^6 +
      1077103131390*v^2*w^5 +
      3779447991150*v^3*w^4 +
      6111423981650*v^4*w^3 +
      4615066484290*v^5*w^2 +
      1335851183530*v^6*w^1 +
      6594236090*v^7 := by
    unfold soft approx4 v w
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < (10*20:ℝ)^7)
  rw [e]
  have : 0 ≤ v := a
  have : 0 ≤ w := b
  positivity

private lemma right1 {x : ℝ} (l : 20 ≤ 20*x) (u : 20*x ≤ 36) :
    0 ≤ soft (4-x^2) - (approx4 x (4-x^2)-10000) := by
  have a := sub_nonneg.mpr l
  have b := sub_nonneg.mpr u
  let v := 20*x-20
  let w := 36-20*x
  have e : ((16*20:ℝ)^7)*(soft (4-x^2) - (approx4 x (4-x^2)-10000)) =
      1802240000000*w^7 +
      7399424000000*v^1*w^6 +
      11056742400000*v^2*w^5 +
      6988677120000*v^3*w^4 +
      1494155264000*v^4*w^3 +
      17127833600*v^5*w^2 +
      74114662400*v^6*w^1 +
      30076436480*v^7 := by
    unfold soft approx4 v w
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < (16*20:ℝ)^7)
  rw [e]
  have : 0 ≤ v := a
  have : 0 ≤ w := b
  positivity

private lemma right2 {x : ℝ} (l : 36 ≤ 20*x) (u : 20*x ≤ 47) :
    0 ≤ soft (4-x^2) - (approx4 x (4-x^2)-10000) := by
  have a := sub_nonneg.mpr l
  have b := sub_nonneg.mpr u
  let v := 20*x-36
  let w := 47-20*x
  have e : ((11*20:ℝ)^7)*(soft (4-x^2) - (approx4 x (4-x^2)-10000)) =
      30076436480*w^7 +
      304324075520*v^1*w^6 +
      1290782443520*v^2*w^5 +
      2464840774400*v^3*w^4 +
      2153728108800*v^4*w^3 +
      744317938560*v^5*w^2 +
      61704829640*v^6*w^1 +
      23393645090*v^7 := by
    unfold soft approx4 v w
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < (11*20:ℝ)^7)
  rw [e]
  have : 0 ≤ v := a
  have : 0 ≤ w := b
  positivity

private lemma right3 {x : ℝ} (l : 47 ≤ 20*x) (u : 20*x ≤ 53) :
    0 ≤ soft (4-x^2) - (approx4 x (4-x^2)-10000) := by
  have a := sub_nonneg.mpr l
  have b := sub_nonneg.mpr u
  let v := 20*x-47
  let w := 53-20*x
  have e : ((6*20:ℝ)^7)*(soft (4-x^2) - (approx4 x (4-x^2)-10000)) =
      23393645090*w^7 +
      219419526170*v^1*w^6 +
      1082711752890*v^2*w^5 +
      3178151196850*v^3*w^4 +
      5532800782150*v^4*w^3 +
      5565771904110*v^5*w^2 +
      2985409620830*v^6*w^1 +
      660981571910*v^7 := by
    unfold soft approx4 v w
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < (6*20:ℝ)^7)
  rw [e]
  have : 0 ≤ v := a
  have : 0 ≤ w := b
  positivity

theorem approx4_interval {x : ℝ} (l : 20 ≤ 20*x) (u : 20*x ≤ 53) :
    |approx4 x (4-x^2)-10000| ≤ soft (4-x^2) := by
  rw [abs_le]
  constructor
  · rcases le_total (20*x) 43 with k|k
    · linarith only [left1 l k]
    · linarith only [left2 k u]
  rcases le_total (20*x) 36 with k|k
  · linarith only [right1 l k]
  rcases le_total (20*x) 47 with t|t
  · linarith only [right2 k t]
  · linarith only [right3 t u]
#print axioms approx4_interval
end Bounds552.Cubic
