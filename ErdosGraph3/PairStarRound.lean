import ErdosGraph3.PairStarTest

/-!
# From indicator rectangles to arbitrary bounded masks

At a fixed second mask, the excess is linear in the first.
The best first mask takes its maximum value wherever the
coefficient is nonnegative. Do the same on the other side.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {F : X → V → ℝ} {G : Y → V → ℝ} {f : X → ℝ} {g : Y → ℝ}

def Rectangle (μ : Law V) (σ : Law X) (F : X → V → ℝ) (c e : ℝ) : Prop :=
  ∀ (P : X → Prop) (Q : V → Prop),
    val μ σ F (fun x => ind (P x)) (fun w => ind (Q w)) ≤ c*pr σ P*pr μ Q + e

def gap (μ : Law V) (σ : Law X) (F : X → V → ℝ) (c : ℝ) (f : X → ℝ) (g : V → ℝ) :=
  val μ σ F f g - c*mean σ f * mean μ g

lemma gap_swap (μ : Law V) (σ : Law X) (F : X → V → ℝ) (c : ℝ)
    (f : X → ℝ) (g : V → ℝ) :
    gap μ σ F c f g = gap σ μ (fun w x => F x w) c g f := by
  have e : val μ σ F f g = val σ μ (fun w x => F x w) g f := by
    simp only [val,←left]
    rw [swap σ μ]
    exact mean_eq μ fun _ => mean_eq σ fun _ => by ring
  rw [gap,gap,e]
  ring

lemma round (σ : Law X) (f w : X → ℝ) (h : ∀ x, 0 ≤ f x ∧ f x ≤ B) :
    mean σ (fun x => f x * w x) ≤
      B * mean σ (fun x => ind (0 ≤ w x) * w x) := by
  rw [←left]
  apply mean_mono
  intro x
  by_cases l : 0 ≤ w x
  · rw [show ind (0 ≤ w x) = 1 from if_pos l,one_mul]
    exact mul_le_mul_of_nonneg_right (h x).2 l
  rw [show ind (0 ≤ w x) = 0 from if_neg l,zero_mul,mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (h x).1 (not_le.mp l).le

lemma reduce_gap (μ : Law V) (σ : Law X) (F : X → V → ℝ) (c : ℝ) (f : X → ℝ) (g : V → ℝ)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ B) :
    ∃ P : X → Prop, gap μ σ F c f g ≤ B * gap μ σ F c (fun x => ind (P x)) g := by
  let w := fun x => mean μ (fun v => F x v * g v) - c * mean μ g
  have l : ∀ u, gap μ σ F c u g = mean σ (fun x => u x * w x) := by
    intro u
    unfold w
    simp only [mul_sub,mean_sub,right,←mul_assoc,gap,val]
    ring
  refine ⟨fun x => 0 ≤ w x,?_⟩
  rw [l,l]
  exact round σ f w h

theorem Rectangle.test (h : Rectangle μ σ F c e) : Test μ σ F c e := by
  intro f g B a u v
  obtain ⟨P,l⟩ := reduce_gap μ σ F c f g u
  rw [one_mul,gap_swap μ σ F c (fun x => ind (P x))] at l
  obtain ⟨Q,j⟩ := reduce_gap σ μ (fun w x => F x w) c g (fun x => ind (P x)) v
  rw [gap_swap σ μ _ c (fun w => ind (Q w))] at j
  have w := h P Q
  rw [event,event] at w
  have q : gap μ σ F c (fun x => ind (P x)) (fun w => ind (Q w)) ≤ e := by
    unfold gap
    linarith only [w]
  have t := l.trans (j.trans (mul_le_mul_of_nonneg_left q a))
  unfold gap at t
  linarith only [t]

theorem Test.rectangle (h : Test μ σ F c e) : Rectangle μ σ F c e := by
  intro P Q
  rw [event,event]
  simpa only [mul_one] using h _ _ 1 zero_le_one
    (fun x => ⟨ind_pos (P x),ind_le _⟩) (fun w => ⟨ind_pos (Q w),ind_le _⟩)

#print axioms Rectangle.test
#print axioms Test.rectangle
end Bounds562.Star
