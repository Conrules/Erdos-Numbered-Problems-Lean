import ErdosGraph3.PairStarRound

/-!
# Composing upper tests with a common log cap

For k leaves retain multiplier exp(kδ) and additive error
k exp(kL-H). The estimate holds on any product tree and will
also apply to the two independent copies in the moment bound.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {F : X → V → ℝ} {G : Y → V → ℝ} {f : X → ℝ} {g : Y → ℝ}

structure Kernel (μ : Law V) (σ : Law X) (F : X → V → ℝ) (k : ℕ)
    (L H δ : ℝ) : Prop where
  values : ∀ x v, 0 ≤ F x v ∧ F x v ≤ exp (k*L)
  test : Test μ σ F (exp (k*δ)) (k*exp (k*L-H))

lemma Kernel.one (l : 0 ≤ L) (h : Rectangle μ σ F (1+δ) (exp (-H)))
    (q : ∀ x v, 0 ≤ F x v ∧ F x v ≤ exp L) : Kernel μ σ F 1 L H δ := by
  constructor
  · simpa only [Nat.cast_one,one_mul] using q
  apply h.test.weaken
  · simpa [add_comm] using add_one_le_exp δ
  rw [Nat.cast_one,one_mul,one_mul,exp_le_exp]
  linarith only [l]

lemma Kernel.nonneg (u : Kernel μ σ F k L H δ) (x : X) : 0 ≤ z μ F x :=
  mean_nonneg _ fun v => (u.values x v).1

lemma Kernel.max (u : Kernel μ σ F k L H δ) (x : X) : z μ F x ≤ exp (k*L) :=
  mean_le _ fun v => (u.values x v).2

theorem Kernel.combine (u : Kernel μ σ F k L H δ) (v : Kernel μ τ G m L H δ)
    (h : δ ≤ L) : Kernel μ (σ.prod τ) (join F G) (k+m) L H δ := by
  constructor
  · rintro ⟨x,y⟩ w
    rw [Nat.cast_add,add_mul,exp_add]
    exact ⟨mul_nonneg (u.values x w).1 (v.values y w).1,
      mul_le_mul (u.values x w).2 (v.values y w).2 (v.values y w).1 (exp_pos _).le⟩
  have y := u.test.append v.test (exp_pos _).le (exp_pos _).le v.values
  apply y.weaken
  · rw [Nat.cast_add,add_mul,exp_add]
  rw [Nat.cast_add,add_mul,add_mul]
  apply add_le_add
  · rw [mul_assoc,←exp_add,show k*L-H+m*L = k*L+m*L-H by ring]
  rw [mul_left_comm,←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)])) (by positivity)

#print axioms Kernel.one
#print axioms Kernel.combine
end Bounds562.Star
