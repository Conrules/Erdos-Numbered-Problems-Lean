import ErdosGraph3.EarlyRamseyCriterion

/-!
# Finite expectations for one-sided pair tests

We examine the pair-star estimate used in Section 2 of
Hexagon 2612.02598v2. The argument below uses only real
functions on finite probability spaces, with independent
copies implemented by the product of the two laws.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

def mean (σ : Law X) (f : X → ℝ) := ∑ x, σ x * f x

def ind (P : Prop) : ℝ := if P then 1 else 0

lemma ind_pos (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num
lemma ind_le (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> norm_num

lemma mean_const (σ : Law X) (c : ℝ) : mean σ (fun _ => c) = c := by
  rw [mean,←Finset.sum_mul,σ.total,one_mul]

lemma mean_mono (σ : Law X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : mean σ f ≤ mean σ g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (σ.pos x)

lemma mean_le (σ : Law X) {f : X → ℝ} (h : ∀ x, f x ≤ c) : mean σ f ≤ c :=
  (mean_mono σ h).trans_eq (mean_const _ _)

lemma mean_nonneg (σ : Law X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean σ f :=
  sum_nonneg fun x _ => mul_nonneg (σ.pos x) (h x)

lemma mean_eq (σ : Law X) {f g : X → ℝ} (h : ∀ x, f x = g x) : mean σ f = mean σ g :=
  congrArg (mean σ) (funext h)

lemma mean_add (σ : Law X) (f g : X → ℝ) :
    mean σ (fun x => f x + g x) = mean σ f + mean σ g := by
  simp only [mean,mul_add,sum_add_distrib]

lemma mean_sub (σ : Law X) (f g : X → ℝ) :
    mean σ (fun x => f x - g x) = mean σ f - mean σ g := by
  simp only [mean,mul_sub,sum_sub_distrib]

lemma left (σ : Law X) (c : ℝ) (f : X → ℝ) :
    mean σ (fun x => c * f x) = c * mean σ f := by
  unfold mean
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma right (σ : Law X) (f : X → ℝ) (c : ℝ) :
    mean σ (fun x => f x * c) = mean σ f * c := by
  simp only [mean,Finset.sum_mul,mul_assoc]

lemma swap (σ : Law X) (τ : Law Y) (f : X → Y → ℝ) :
    mean σ (fun x => mean τ (f x)) = mean τ (fun y => mean σ (fun x => f x y)) := by
  simp only [mean,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma split (σ : Law X) (τ : Law Y) (f : X × Y → ℝ) :
    mean (σ.prod τ) f = mean σ (fun x => mean τ (fun y => f (x,y))) := by
  unfold mean
  rw [Fintype.sum_prod_type]
  simp only [Law.prod,mul_assoc,Finset.mul_sum]

lemma event (σ : Law X) (P : X → Prop) :
    pr σ P = mean σ (fun x => ind (P x)) := by
  simp [pr,avg,mean,ind,mul_ite]

#print axioms swap
#print axioms split
#print axioms event
end Bounds562.Star
