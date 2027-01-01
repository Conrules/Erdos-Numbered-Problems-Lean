import ErdosGraph3.GraphStarExtension

/-!
# Pair stars under a test on whole lists

We treat the second hypothesis (2.5) in Lemma 2.2 of
Hexagon 2612.02598v2. Mask tests above 1+b/2 yield upper
tail bounds. A separate argument will convert the upper tails
of lists with copies into a two-sided conclusion.
-/

noncomputable section
namespace Bounds562.Star.Copies
open Finset Real Split
open scoped Classical

variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
  {μ : Law V} {σ : Law X} {τ : Law Y}
  {a b c d e H L M R q δ η : ℝ} {k m n p : ℕ}

variable {F : X → V → ℝ} {G : Y → V → ℝ}

def Mask (μ : Law V) (σ : Law X) (F : X → V → ℝ) (b H : ℝ) : Prop :=
  ∀ P : X → Prop, mean σ (fun x => ind (P x) * z μ F x) ≤
    (1+b/2)*pr σ P + exp (-H)

def tail (H b : ℝ) := 2*exp (-H)/b

theorem Mask.upper (t : Mask μ σ F b H) (l : 0 < b) :
    pr σ (high μ F b) ≤ tail H b := by
  have j := t (high μ F b)
  have w : (1+b)*pr σ (high μ F b) ≤
      mean σ (fun x => ind (high μ F b x)*z μ F x) := by
    rw [event,←left]
    apply mean_mono
    intro x
    by_cases u : high μ F b x
    · rw [show ind (high μ F b x) = 1 from if_pos u,mul_one,one_mul]
      exact le_of_lt u
    rw [show ind (high μ F b x) = 0 from if_neg u,zero_mul,mul_zero]
  rw [tail,le_div_iff₀ l]
  linarith only [w,j]

lemma Mask.of_test (t : Test μ σ F c e) (h : c ≤ 1+b/2) (v : e ≤ exp (-H)) :
    Mask μ σ F b H := by
  intro P
  have j := (t.weaken h v) (fun x => ind (P x)) (fun _ => 1) 1 zero_le_one
    (fun _ => ⟨ind_pos _,ind_le _⟩) (fun _ => ⟨zero_le_one,le_rfl⟩)
  simp only [val,mul_one,mean_const] at j
  rw [event]
  exact j

lemma relax (t : Bound μ σ τ F G b M η) (v : b ≤ a) :
    Bound μ σ τ F G a M η := by
  refine ⟨t.cap,le_trans (avg_mono _ (fun _ => zero_le_one) ?_) t.tail⟩
  intro s y
  exact lt_of_le_of_lt (add_le_add le_rfl v) y

#print axioms Mask.upper
#print axioms Mask.of_test
#print axioms relax
end Bounds562.Star.Copies
