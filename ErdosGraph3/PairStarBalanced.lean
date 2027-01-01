import ErdosGraph3.PairStarTolerance

/-!
# Combining pair-star estimates over independent halves

The accumulated lower-tail charge counts only the internal
vertices of the merge tree. All three one-sided estimates
needed at each merge follow from the rectangle tests.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {F : X → V → ℝ} {G : Y → V → ℝ} {f : X → ℝ} {g : Y → ℝ}

structure Checked (μ : Law V) (σ : Law X) (F : X → V → ℝ) (P : X → Prop)
    (k n p : ℕ) (L H b δ : ℝ) : Prop where
  kernel : Kernel μ σ F k L H δ
  lower : pr σ (fail μ F P (tol k b)) ≤ (k-1:ℝ)*unitError n p L H b

variable {P : X → Prop} {Q : Y → Prop}

lemma seed (k : Kernel μ σ F 1 L H δ) (n p : ℕ) (b : ℝ) :
    Checked μ σ F (fun x => 1-b ≤ z μ F x) 1 n p L H b δ := by
  refine ⟨k,?_⟩
  have f : ∀ x, ¬fail μ F (fun x => 1-b ≤ z μ F x) (tol 1 b) x :=
    fun x g => (by rw [tol_one] at g; exact g.2.not_ge g.1)
  rw [pr,avg_never _ _ f]
  simp

lemma factor_cost (h : 1 ≤ k) (j : k+k ≤ n) (v : 0 < b) (p : ℕ) (L H : ℝ) :
    2 * (((2*tol k b+b)/(2*tol k b+3*b))^p +
      ((top n L+1)/(2*tol k b+3*b))^p * noise n L H b) ≤ unitError n p L H b := by
  have t := tol_pos h v.le
  have y : 0 ≤ top n L+1 := by unfold top; positivity
  have e : (top n L+1)/(2*tol k b+3*b) ≤ (top n L+1)/b :=
    div_le_div_of_nonneg_left y v (by linarith only [t,v])
  exact mul_le_mul_of_nonneg_left (add_le_add (attenuate h j v p)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e p)
      (noise_nonneg n L H v))) (by norm_num)

theorem Checked.merge (w : Range n L δ b) (e : Odd p) (a : 1 ≤ k) (j : k+k ≤ n)
    (u : Checked μ σ F P k n p L H b δ) (v : Checked μ τ G Q k n p L H b δ) :
    Checked μ (σ.prod τ) (join F G) (both P Q) (k+k) n p L H b δ := by
  refine ⟨u.kernel.combine v.kernel w.narrow,?_⟩
  have j₁ : k+k ≤ 2*n := by omega
  have t := Star.merge e (tol_pos a w.bpos.le) w.bpos (exp_pos _).le
    u.kernel.nonneg v.kernel.nonneg (u.kernel.bound w v.kernel j₁)
    (u.kernel.bound w u.kernel j₁) (v.kernel.bound w v.kernel j₁) P Q
  rw [tol_add,Nat.cast_add]
  refine t.trans ((add_le_add (add_le_add u.lower v.lower)
    (factor_cost a j w.bpos p L H)).trans ?_)
  exact le_of_eq (by ring)

#print axioms seed
#print axioms factor_cost
#print axioms Checked.merge
end Bounds562.Star
