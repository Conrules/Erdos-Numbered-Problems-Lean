import ErdosGraph3.SplitScreenLoss

/-!
# A fixed screen before choosing new leaf laws

Retain an existing screen, a factor two for the row marginal,
and a loss at most 2η in each retained row. Joint discrepancy
at most δη/4 suffices to bound the total screen loss by 2δ.
-/

noncomputable section
namespace Bounds562.Star.Screen
open Finset Real Split
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ ρ ξ ζ : Law X} {ν τ : Law Y} {F G : X → Y → ℝ}
  {a b c r R L H M δ η ε e : ℝ}

variable {S : X → Prop}

def accept (μ ρ : Law X) (S : X → Prop) (D : X → ℝ) (η : ℝ) (x : X) :=
  S x ∧ μ x ≤ 2*ρ x ∧ D x ≤ 2*η

def outside (S : X → Prop) (x : X) := ¬ S x

lemma screen_point {D : X → ℝ} (v : 0 < η) (h : ∀ x, 0 ≤ D x)
    (μ ρ : Law X) (S : X → Prop) (x : X) :
    2*η*(μ x * ind (outside (accept μ ρ S D η) x)) ≤
      2*η*(ρ x * ind (outside S x)) + 4*η* |μ x - ρ x| + μ x * D x := by
  have a := μ.pos x
  have b := ρ.pos x
  have r := abs_nonneg (μ x - ρ x)
  have t := mul_nonneg a (h x)
  have d := mul_le_mul_of_nonneg_left (le_abs_self (μ x - ρ x)) v.le
  have i := mul_nonneg v.le r
  have j := mul_nonneg v.le (mul_nonneg b (ind_pos (outside S x)))
  by_cases q : outside (accept μ ρ S D η) x
  · rw [show ind (outside (accept μ ρ S D η) x) = 1 from if_pos q,mul_one]
    by_cases z : S x
    · by_cases u : μ x ≤ 2*ρ x
      · have y : 2*η < D x := lt_of_not_ge (fun l => q ⟨z,u,l⟩)
        linarith only [mul_le_mul_of_nonneg_left y.le a,j,i]
      have k := mul_le_mul_of_nonneg_left (le_of_not_ge u) v.le
      linarith only [d,j,k,t]
    rw [show ind (outside S x) = 1 from if_pos z,mul_one]
    linarith only [d,i,t]
  rw [show ind (outside (accept μ ρ S D η) x) = 0 from if_neg q,mul_zero,mul_zero]
  linarith only [j,i,t]

lemma screen_sum {D : X → ℝ} (v : 0 < η) (h : ∀ x, 0 ≤ D x)
    (μ ρ : Law X) (S : X → Prop) :
    2*η*pr μ (outside (accept μ ρ S D η)) ≤
      2*η*pr ρ (outside S) + 4*η*dist μ ρ + mean μ D := by
  rw [event,event,mean,mean,dist,mean,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum fun x _ => screen_point v h μ ρ S x

def screen (μ ρ : Law X) (ν τ : Law Y) (F G : X → Y → ℝ) (S : X → Prop) (η : ℝ) :=
  accept μ ρ S (missing ν τ F G) η

theorem Pair.screen_loss (p : Pair μ ν F) (q : Pair ρ τ G)
    (v : 0 < η) (w : η ≤ 1) (h : pr ρ (outside S) ≤ δ)
    (u : gap μ ν F ρ τ G ≤ δ*η/4) :
    pr μ (outside (screen μ ρ ν τ F G S η)) ≤ 2*δ := by
  have t := screen_sum (D := missing ν τ F G) v
    (fun x => mean_nonneg τ (fun y => loss_pos ν τ F G x y)) μ ρ S
  have j := (pr_nonneg ρ _).trans h
  have i := mul_le_mul_of_nonneg_left h v.le
  have r : 0 ≤ dist μ ρ := sum_nonneg fun _ _ => abs_nonneg _
  unfold screen
  apply le_of_mul_le_mul_left _ v
  linarith only [t,p.mean_loss q,p.left q,u,i,mul_nonneg j v.le,
    mul_le_mul_of_nonneg_right w r]

#print axioms screen_sum
#print axioms Pair.screen_loss
end Bounds562.Star.Screen
