import ErdosGraph3.SplitScreenClip

/-!
# Controlling the discarded part by the joint law discrepancy

Summing the lost second row mass under the first row marginal
costs at most three times the L1 distance of the two joint laws.
We charge the joint discrepancy and both marginal discrepancies.
-/

noncomputable section
namespace Bounds562.Star.Screen
open Finset Real Split
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ ρ ξ ζ : Law X} {ν τ : Law Y} {F G : X → Y → ℝ}
  {a b c r R L H M δ η ε e : ℝ}

def keep (ν τ : Law Y) (F G : X → Y → ℝ) (x : X) (y : Y) :=
  common (ν y) (τ y) (F x y) (G x y)

def loss (ν τ : Law Y) (F G : X → Y → ℝ) (x : X) (y : Y) :=
  G x y - keep ν τ F G x y

omit [Fintype X] in
lemma loss_pos (ν τ : Law Y) (F G : X → Y → ℝ) (x : X) (y : Y) :
    0 ≤ loss ν τ F G x y := sub_nonneg.mpr (common_right _ _ _ _)

lemma Pair.loss_le (p : Pair μ ν F) (q : Pair ρ τ G) (x : X) (y : Y) :
    loss ν τ F G x y ≤ G x y :=
  sub_le_self _ (common_pos (p.pos x y) (q.pos x y) (ν.pos _) (τ.pos _))

lemma Pair.entry (p : Pair μ ν F) (q : Pair ρ τ G) (x : X) (y : Y) :
    μ x * (τ y * loss ν τ F G x y) ≤
      |law μ ν F x y - law ρ τ G x y| +
      |μ x - ρ x| * (τ y * G x y) + |ν y - τ y| * (μ x * F x y) := by
  have v := mul_le_mul_of_nonneg_left
    (clipped (u := ν y) (τ.pos y) (p.pos x y) (G x y)) (μ.pos x)
  have t := abs_sub_le (law μ ν F x y) (law ρ τ G x y) (μ x * (τ y * G x y))
  change |law μ ν F x y - μ x * (τ y * G x y)| ≤ _ + |ρ x * (τ y * G x y) - μ x * (τ y * G x y)| at t
  rw [←sub_mul,abs_mul,abs_of_nonneg (mul_nonneg (τ.pos y) (q.pos x y)),abs_sub_comm (ρ x)] at t
  have j : μ x * |ν y * F x y - τ y * G x y| =
      |law μ ν F x y - μ x * (τ y * G x y)| := by
    rw [law,←mul_sub,abs_mul,abs_of_nonneg (μ.pos x)]
  unfold loss keep
  linarith only [v,j,t]

def missing (ν τ : Law Y) (F G : X → Y → ℝ) (x : X) := mean τ (loss ν τ F G x)

lemma center_price (q : Pair ρ τ G) (μ : Law X) :
    (∑ x, ∑ y, |μ x - ρ x| * (τ y * G x y)) = dist μ ρ := by
  apply sum_congr rfl
  intro x _
  rw [←Finset.mul_sum]
  change _ * mean τ (G x) = _
  rw [q.row,mul_one]

lemma other_price (p : Pair μ ν F) (τ : Law Y) :
    (∑ x, ∑ y, |ν y - τ y| * (μ x * F x y)) = dist ν τ := by
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [←Finset.mul_sum]
  change _ * mean μ (fun x => F x y) = _
  rw [p.col,mul_one]

theorem Pair.mean_loss (p : Pair μ ν F) (q : Pair ρ τ G) :
    mean μ (missing ν τ F G) ≤ 3 * gap μ ν F ρ τ G := by
  have h := sum_le_sum (s := (univ : Finset X)) fun x _ =>
    sum_le_sum (s := (univ : Finset Y)) fun y _ => p.entry q x y
  simp only [sum_add_distrib] at h
  have s : (∑ x, ∑ y, μ x * (τ y * loss ν τ F G x y)) = mean μ (missing ν τ F G) := by
    simp only [mean,missing,Finset.mul_sum]
  rw [s] at h
  rw [center_price q,other_price p] at h
  exact h.trans (show gap μ ν F ρ τ G + dist μ ρ + dist ν τ ≤ _ by
    linarith only [p.left q,p.right q])

#print axioms Pair.entry
#print axioms Pair.mean_loss
end Bounds562.Star.Screen
