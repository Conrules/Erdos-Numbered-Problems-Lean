import ErdosGraph3.PairStarGeneral

/-!
# One marked block and all new leaves at once

A test on the new block controls a mask of the centre depending
on all old leaves. The probability estimate is for the joint
sample. A sign will be handled by two nonnegative masks.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {F : X → V → ℝ} {G : Y → V → ℝ} {f : X → ℝ} {g : Y → ℝ}

variable {D : X → V → ℝ}

def exceed (μ : Law V) (G : Y → V → ℝ) (g : V → ℝ) (c b : ℝ) (y : Y) :=
  c*mean μ g + b < mean μ (fun w => G y w * g w)

theorem Test.extra (u : Test μ τ G c e) (v : 0 < b) (h : 0 ≤ A)
    {g : V → ℝ} (l : ∀ w, 0 ≤ g w ∧ g w ≤ A) :
    pr τ (exceed μ G g c b) ≤ e*A/b := by
  let P := exceed μ G g c b
  let a := fun y => ind (P y)
  have w := u a g A h (fun _ => ⟨ind_pos _,ind_le _⟩) l
  have t : (c*mean μ g + b) * mean τ a ≤ val μ τ G a g := by
    rw [←left,val]
    apply mean_mono
    intro y
    by_cases k : P y
    · rw [show a y = 1 from if_pos k,mul_one,one_mul]
      exact le_of_lt k
    rw [show a y = 0 from if_neg k,mul_zero,zero_mul]
  rw [event,le_div_iff₀ v]
  change mean τ a * b ≤ _
  linarith only [w,t]

lemma slices {P : X × Y → Prop}
    (h : ∀ x, pr τ (fun y => P (x,y)) ≤ e) : pr (σ.prod τ) P ≤ e := by
  rw [event,split]
  exact mean_le σ (fun x => by rw [←event]; exact h x)

def excursion (μ : Law V) (F : X → V → ℝ) (G : Y → V → ℝ) (c b : ℝ) (s : X × Y) :=
  c * z μ F s.1 + b < z μ (join F G) s

theorem Test.excursions (u : Test μ τ G c e) (v : 0 < b) (h : 0 ≤ A)
    (l : ∀ x w, 0 ≤ F x w ∧ F x w ≤ A) (σ : Law X) :
    pr (σ.prod τ) (excursion μ F G c b) ≤ e*A/b := by
  apply slices
  intro x
  refine le_trans (avg_mono _ (fun _ => zero_le_one) ?_) (u.extra v h (l x))
  intro y a
  have w : mean μ (fun t => G y t * F x t) = z μ (join F G) (x,y) :=
    mean_eq μ fun t => mul_comm _ _
  unfold exceed
  rw [w]
  exact a

lemma union {P Q D : X → Prop} (σ : Law X) (h : ∀ x, D x → P x ∨ Q x) :
    pr σ D ≤ pr σ P + pr σ Q := by
  rw [event,event,event,←mean_add]
  apply mean_mono
  intro x
  by_cases a : D x
  · rcases h x a with k|k
    · rw [show ind (P x) = 1 from if_pos k]
      exact le_add_of_le_of_nonneg (ind_le _) (ind_pos _)
    rw [show ind (Q x) = 1 from if_pos k]
    exact le_add_of_nonneg_of_le (ind_pos _) (ind_le _)
  rw [show ind (D x) = 0 from if_neg a]
  exact add_nonneg (ind_pos _) (ind_pos _)

#print axioms Test.extra
#print axioms Test.excursions
end Bounds562.Star
