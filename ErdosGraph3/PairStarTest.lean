import ErdosGraph3.PairStarMerge

/-!
# One-sided rectangular tests under multiplication

The leaf mask takes values in [0,1]. The centre mask is
allowed a scale B. This is the bounded-mask form of the pair
test, with the additive error multiplied by B. Joining allows
an arbitrary mask of the whole joint leaf, without a product
restriction on this mask.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {F : X → V → ℝ} {G : Y → V → ℝ} {f : X → ℝ} {g : Y → ℝ}

def val (μ : Law V) (σ : Law X) (F : X → V → ℝ) (f : X → ℝ) (g : V → ℝ) :=
  mean σ (fun x => f x * mean μ (fun w => F x w * g w))

def Test (μ : Law V) (σ : Law X) (F : X → V → ℝ) (c e : ℝ) : Prop :=
  ∀ (f : X → ℝ) (g : V → ℝ) (B : ℝ), 0 ≤ B →
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ w, 0 ≤ g w ∧ g w ≤ B) →
    val μ σ F f g ≤ c * mean σ f * mean μ g + e*B

lemma Test.weaken (k : Test μ σ F c e) (s : c ≤ A) (h : e ≤ ε) : Test μ σ F A ε := by
  intro f g B l u v
  have i := mean_nonneg σ (fun x => (u x).1)
  have j := mean_nonneg μ (fun w => (v w).1)
  exact (k f g B l u v).trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s i) j)
    (mul_le_mul_of_nonneg_right h l))

lemma regroup (μ : Law V) (σ : Law X) (τ : Law Y)
    (F : X → V → ℝ) (G : Y → V → ℝ) (f : X × Y → ℝ) (g : V → ℝ) :
    val μ (σ.prod τ) (join F G) f g = mean τ (fun y =>
      val μ σ F (fun x => f (x,y)) (fun w => G y w * g w)) := by
  rw [val,split,swap]
  simp only [val,join,mul_assoc]

theorem Test.append (k : Test μ σ F c e) (l : Test μ τ G d ε)
    (x : 0 ≤ c) (a : 0 ≤ A) (o : ∀ y w, 0 ≤ G y w ∧ G y w ≤ A) :
    Test μ (σ.prod τ) (join F G) (c*d) (e*A+c*ε) := by
  intro f g B b u v
  let f' := fun y => mean σ (fun x => f (x,y))
  have j : ∀ y, 0 ≤ f' y ∧ f' y ≤ 1 :=
    fun y => ⟨mean_nonneg _ (fun _ => (u _).1),mean_le _ (fun _ => (u _).2)⟩
  have q : mean (σ.prod τ) f = mean τ f' := by rw [split,swap]
  rw [regroup,q]
  have h := mean_mono τ (fun y => k (fun x => f (x,y)) (fun w => G y w * g w)
    (A*B) (mul_nonneg a b) (fun x => u (x,y))
    (fun w => ⟨mul_nonneg (o y w).1 (v w).1,
      mul_le_mul (o y w).2 (v w).2 (v w).1 a⟩))
  rw [mean_add,mean_const] at h
  have t := mul_le_mul_of_nonneg_left (l f' g B b j v) x
  refine h.trans ?_
  change mean τ (fun y => c * f' y * mean μ (fun w => G y w * g w)) + e*(A*B) ≤ _
  simp_rw [mul_assoc c (f' _)]
  rw [left]
  unfold val at t
  linarith only [t]

#print axioms Test.append
end Bounds562.Star
