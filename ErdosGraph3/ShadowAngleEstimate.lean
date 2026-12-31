import ErdosGraph3.ShadowAngleShadow

/-!
# An improved triangle estimate

At positive quadratic edge density the exceptional term
is negligible compared with the degree second moment.
This makes the new estimate compatible with the earlier
bound from row approximation.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

open Rows

variable {V : Type} [Fintype V] {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

def level (h κ : ℕ) := ratio κ * (side h)⁻¹

lemma level_nn (h κ : ℕ) : 0 ≤ level h κ :=
  mul_nonneg (ratio_nn _) (inv_nonneg.mpr (side_pos _).le)

theorem estimate (a : Sparse H h (κ+3)) (l : Linear H h) :
    side h * triangles (graph H) ≤ level h κ * moment (graph H) +
    (side h)^2 * total (graph H) + side h * remainder κ * Energy.mass H := by
  have p := total_bound a.shape l
  have q := mul_le_mul_of_nonneg_left (amortized a l (valid H)) (side_pos h).le
  have r := mul_le_mul_of_nonneg_left (moment_bound a.shape l) (level_nn h κ)
  have y : level h κ * (side h)^2 = side h * ratio κ := by
    rw [level,sq,← mul_assoc, mul_assoc (ratio κ),inv_mul_cancel₀ (side_pos h).ne',
      mul_one,mul_comm]
  rw [← mul_assoc,y] at r
  linarith only [p,q,r]

lemma dense_cap (a : Sparse H h (κ+3)) (l : Linear H h) (p : 0 < Energy.order V)
    (u : 0 < ε) (v : 0 < δ)
    (t : side h * remainder κ ≤ δ*(volume h)^2*ε*Energy.order V)
    (s : ε * (Energy.order V)^2 ≤ Energy.mass H) :
    Many.Cap H h (level h κ + δ) := by
  have i := volume_pos h
  have w : total (graph H) = volume h * Energy.mass H := by
    rw [total_eq,weight_eq a.shape l]
    rfl
  have y : volume h*ε * (Energy.order V)^2 ≤ total (graph H) := by
    rw [w,mul_assoc]
    exact mul_le_mul_of_nonneg_left s i.le
  have g := (large p (mul_pos i u).le y).1
  rw [w] at g
  have r := mul_le_mul_of_nonneg_right t (Energy.mass_nn H)
  unfold Many.Cap
  linarith only [estimate a l,r,mul_le_mul_of_nonneg_left g v.le]

#print axioms level_nn
#print axioms estimate
#print axioms dense_cap
end Bounds1178.Angles
