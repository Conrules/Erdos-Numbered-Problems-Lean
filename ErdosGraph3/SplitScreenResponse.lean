import ErdosGraph3.SplitScreenAccept

/-!
# Transfer with coefficient one on the reference response

For any mask with values in [0,1], the cost of transferring
a two-row response is bounded by two one-row loss integrals.
This estimate is pointwise, with no exceptional set yet.
-/

noncomputable section
namespace Bounds562.Star.Screen
open Finset Real Split
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ ρ ξ ζ : Law X} {ν τ : Law Y} {F G : X → Y → ℝ}
  {a b c r R L H M δ η ε e : ℝ}

variable {B : X → X → Y → ℝ}

def response (ν : Law Y) (F : X → Y → ℝ) (B : X → X → Y → ℝ) (x z : X) :=
  mean ν fun y => F x y * F z y * B x z y

def cost (ν τ : Law Y) (F G : X → Y → ℝ) (x z : X) :=
  mean τ fun y => G z y * loss ν τ F G x y

lemma spill {u v w t i : ℝ} (j : i ≤ 1)
    (ku : 0 ≤ w) (kv : 0 ≤ t) (a : w ≤ u) (b : t ≤ v) :
    u*v*i ≤ w*t*i + v*(u-w) + u*(v-t) := by
  have h := sub_nonneg.mpr (mul_le_mul a b kv (ku.trans a))
  linarith only [mul_le_mul_of_nonneg_left j h,
    mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

lemma Pair.compare (p : Pair μ ν F) (q : Pair ρ τ G)
    (h : ∀ x z y, 0 ≤ B x z y ∧ B x z y ≤ 1) (x z : X) (y : Y) :
    τ y * (G x y * G z y * B x z y) ≤ ν y * (F x y * F z y * B x z y) +
      τ y * (G z y * loss ν τ F G x y) + τ y * (G x y * loss ν τ F G z y) := by
  let f := keep ν τ F G
  have a : ∀ i, 0 ≤ f i y := fun i =>
    common_pos (p.pos i y) (q.pos i y) (ν.pos y) (τ.pos y)
  have e := mul_le_mul_of_nonneg_left
    (spill (h x z y).2 (a x) (a z)
      (common_right (ν y) (τ y) (F x y) (G x y))
      (common_right (ν y) (τ y) (F z y) (G z y))) (τ.pos y)
  have d : τ y * f x y ≤ ν y * F x y :=
    common_paid (ν.pos y) (τ.pos y) (p.pos x y) _
  have g : f z y ≤ F z y := common_left _ _ _ _
  have r := mul_le_mul_of_nonneg_right (mul_le_mul d g (a z)
    (mul_nonneg (ν.pos y) (p.pos x y))) (h x z y).1
  change _ ≤ _ + τ y * (G z y * (G x y - f x y)) + τ y * (G x y * (G z y - f z y))
  linarith only [e,r]

theorem Pair.response_le (p : Pair μ ν F) (q : Pair ρ τ G)
    (h : ∀ x z y, 0 ≤ B x z y ∧ B x z y ≤ 1) (x z : X) :
    response τ G B x z ≤ response ν F B x z +
      cost ν τ F G x z + cost ν τ F G z x := by
  unfold response cost mean
  rw [←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun y _ => p.compare q h x z y)

#print axioms Pair.compare
#print axioms Pair.response_le
end Bounds562.Star.Screen
