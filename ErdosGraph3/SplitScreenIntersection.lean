import ErdosGraph3.SplitScreenPacket

/-!
# Choosing a single base before any adverse tests

A finite family of screens of total loss at most one half
leaves a common base of log cost at most one. There is no
union bound over choices of future sampling laws or weights.
-/

noncomputable section
namespace Bounds562.Star.Screen
open Finset Real Split
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ ρ ξ ζ : Law X} {ν τ : Law Y} {F G : X → Y → ℝ}
  {a b c r R L H M δ η ε e : ℝ}

theorem select {I : Type} [Fintype I] (μ : Law X) (S : I → X → Prop)
    (v : ∑ i, pr μ (outside (S i)) ≤ 1/2) :
    ∃ ζ : Law X, Dom 1 ζ μ ∧ ∀ i, passes ζ (S i) := by
  let T := univ.filter (fun x => ∀ i, S i x)
  have g : Early.mass μ T + ∑ i, pr μ (outside (S i)) ≥ 1 := by
    have h : Early.mass μ T = mean μ (fun x => ind (∀ i, S i x)) := by
      simp [T,Early.mass,sum_filter,mean,ind,mul_ite]
    simp_rw [event]
    rw [h,←sum_mean,←mean_add]
    have a : ∀ x, 1 ≤ ind (∀ i, S i x) + ∑ i, ind (outside (S i) x) := by
      intro x
      by_cases p : ∀ i, S i x
      · rw [show ind (∀ i, S i x) = 1 from if_pos p]
        exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => ind_pos _))
      obtain ⟨i,j⟩ := not_forall.mp p
      have k : ind (outside (S i) x) = 1 := if_pos j
      exact le_add_of_nonneg_of_le (ind_pos _) (k.ge.trans
        (single_le_sum (fun l _ => ind_pos (outside (S l) x)) (mem_univ i)))
    exact (mean_const μ 1).ge.trans (mean_mono μ a)
  have m : 1/2 ≤ Early.mass μ T := by linarith only [g,v]
  have p : 0 < Early.mass μ T := lt_of_lt_of_le (by norm_num) m
  have e : exp (-(1:ℝ)) ≤ Early.mass μ T := by
    rw [exp_neg]
    exact (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr (by
      nlinarith only [m,add_one_le_exp (1:ℝ)])
  refine ⟨_,Early.restrict_dom p e,?_⟩
  intro i x u
  by_contra j
  have l : x ∉ T := fun y => j ((mem_filter.mp y).2 i)
  simp [Early.restrict,l] at u

#print axioms select
end Bounds562.Star.Screen
