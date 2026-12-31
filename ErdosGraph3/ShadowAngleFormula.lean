import ErdosGraph3.ShadowAngleLinear

/-!
# The improved leading coefficient

Write ρ = 3(k−3)/(k−1). The coefficient is
(ρ/(r−1) + (k−3)/(2(r−2)))/(r²(r−1)).
Thus the saving over the pointwise estimate is
(k−3−ρ)/(r²(r−1)²).
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

def density (s t : ℝ) :=
  (3*(t-3)/((t-1)*(s-1)) + (t-3)/(2*(s-2))) / (s^2*(s-1))

lemma density_eq (q : 3 ≤ r) (p : 4 ≤ k) :
    improved (r-2) (k-3) = density r k := by
  have t : (3:ℝ) ≤ r := by exact_mod_cast q
  have v : (4:ℝ) ≤ k := by exact_mod_cast p
  have a : 0 < (r:ℝ) := by linarith
  have b : 0 < (r:ℝ)-1 := by linarith
  have c : 0 < (r:ℝ)-2 := by linarith
  have d : 0 < (k:ℝ)-1 := by linarith
  unfold improved critical level ratio side Energy.rate volume density
  rw [Nat.cast_sub (by omega : 3 ≤ k), Nat.cast_sub (by omega : 2 ≤ r),
    Nat.cast_ofNat,Nat.cast_ofNat,sub_add_cancel,
    show (r:ℝ)-2+1 = (r:ℝ)-1 by ring,show (k:ℝ)-3+2 = (k:ℝ)-1 by ring,sub_add_cancel]
  field_simp

lemma exact_gain (q : 3 ≤ r) (p : 4 ≤ k) :
    ((k:ℝ)-3)*leading r = density r k + ((k:ℝ)-3-ratio (k-3))/((r:ℝ)^2*(r-1)^2) := by
  have t : (3:ℝ) ≤ r := by exact_mod_cast q
  have v : (4:ℝ) ≤ k := by exact_mod_cast p
  have a : 0 < (r:ℝ) := by linarith
  have b : 0 < (r:ℝ)-1 := by linarith
  have c : 0 < (r:ℝ)-2 := by linarith
  have d : 0 < (k:ℝ)-1 := by linarith
  unfold density leading ratio
  rw [Nat.cast_sub (by omega : 3 ≤ k),Nat.cast_ofNat,show (k:ℝ)-3+2 = (k:ℝ)-1 by ring]
  field_simp
  ring

theorem strict (q : 3 ≤ r) (p : 5 ≤ k) : density r k < ((k:ℝ)-3)*leading r := by
  rw [← density_eq q (by omega : 4 ≤ k),← leading_eq q]
  have w := strict_gain (r-2) (show 2 ≤ k-3 by omega)
  rwa [Nat.cast_sub (by omega : 3 ≤ k),Nat.cast_ofNat] at w

#print axioms density_eq
#print axioms exact_gain
#print axioms strict
end Bounds1178.Angles
