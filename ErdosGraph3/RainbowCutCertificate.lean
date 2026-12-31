import ErdosGraph3.RainbowCutCorrection

/-!
# A finite certificate of total gain

Stop as soon as the excess on the unused columns is
small. Each preceding negative square pays a constant
fraction of the excess that could be lost when its
columns are removed.
-/

noncomputable section
namespace Bounds810.Cuts
open Finset SimpleGraph Filter
open scoped Classical

variable {X Y : Type*} {n : ℕ} {R : X → Y → Prop} {c : X → Y → Fin n}
  {A S D : Finset X} {B T C : Finset Y} {i : Fin n}
  {θ r μ ρ ε δ : ℝ}

variable {w : X → ℝ}

def Uniform (R : X → Y → Prop) (θ ρ : ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ (D : Finset X) (C : Finset Y), #C ≤ n → excess R θ D C ≤ ρ*n*#D + ε

def Certificate (R : X → Y → Prop) (θ r ρ : ℝ) (n : ℕ) (ε : ℝ)
    (A : Finset X) (B : Finset Y) : Prop :=
  ∃ w, Cap R θ ρ n ε B w ∧
    θ*r/2*(excess R θ A B - 2*r*(#A:ℝ)*n) ≤ ∑ x ∈ A, w x

lemma Uniform.stop (h : Uniform R θ ρ n ε) (pt : 0 ≤ θ) (pr : 0 ≤ r)
    (le : excess R θ A B ≤ 2*r*(#A:ℝ)*n) (d : ε ≤ δ) :
    Certificate R θ r ρ n δ A B := by
  refine ⟨fun _ => 0,?_,?_⟩
  · intro D C _ hc
    rw [sum_const_zero,add_zero]
    exact (h D C hc).trans (by gcongr)
  rw [sum_const_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr le)

lemma Certificate.extend (h : Certificate R θ r ρ n ε A (B \ T))
    (pt : 0 ≤ θ) (pr : 0 ≤ r) (s : S ⊆ A) (t : T ⊆ B)
    (e : excess R θ S T + θ*r/2*(#A:ℝ)*#T ≤ 0) :
    Certificate R θ r ρ n (2*ε) A B := by
  obtain ⟨w,b,k⟩ := h
  refine ⟨adjust R θ S T w,b.extend t S,?_⟩
  have d : excess R θ A B ≤ (#A:ℝ)*#T + excess R θ A (B \ T) := by
    rw [← split_cols t R θ A]
    exact add_le_add (excess_le R pt A T) le_rfl
  linarith only [k,adjust_gain s e w,mul_le_mul_of_nonneg_left d
    (show 0 ≤ θ*r/2 by positivity)]

#print axioms Uniform.stop
#print axioms Certificate.extend
end Bounds810.Cuts
