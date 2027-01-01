import ErdosGraph3.PairStarSigned

/-!
# Transferring a certificate to a sublist

By projecting expectations, a list padded to k positions
retains every rectangular test of the padded star. Its pointwise
cap is proved separately and also holds off the support.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I]

lemma mean_project (S : Laws X m) (e : I ↪ idx m) (f : (I → X) → ℝ) :
    mean (draw m S) (fun x => f (view e x)) =
      mean (productLaw (fun i => entry m S (e i))) f := by
  have v : ∀ x, f (view e x) = ∑ y : I → X, ind (view e x = y) * f y := by
    intro x
    rw [sum_eq_single (view e x)]
    · simp [ind]
    · intro y _ h
      rw [show ind (view e x = y) = 0 from if_neg h.symm,zero_mul]
    · simp
  simp_rw [v]
  rw [sum_mean]
  simp only [right,image_atom]
  rfl

omit [DecidableEq I] [Fintype V] [Fintype X] in
lemma kernel_values (h : Fintype.card I ≤ k) (l : 0 ≤ L)
    {F : I → X → V → ℝ} (u : ∀ i x v, 0 ≤ F i x v ∧ F i x v ≤ exp L)
    (x : I → X) (w : V) : 0 ≤ kernel F x w ∧ kernel F x w ≤ exp (k*L) := by
  refine ⟨prod_nonneg (fun i _ => (u i (x i) w).1),?_⟩
  refine le_trans (b := ∏ _i : I, exp L) (prod_le_prod
    (fun i _ => (u i (x i) w).1) (fun i _ => (u i (x i) w).2)) ?_
  rw [prod_const,card_univ,←exp_nat_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) l)

theorem sublist (μ : Law V) (S : I → Law X) (F : I → X → V → ℝ) (σ : Law X)
    (l : Fintype.card I ≤ 2^m) (w : Range n L δ b) (d : Odd p) (y : 2^m ≤ n)
    (u : ∀ i x v, 0 ≤ F i x v ∧ F i x v ≤ exp L)
    (v : ∀ i, Rectangle μ (S i) (F i) (1+δ) (exp (-H))) :
    Checked μ (productLaw S) (kernel F) (large μ F b) (2^m) n p L H b δ := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (idx m) by rw [idx_size]; exact l)
  let S' := addLeaves S e σ
  have t := (padded μ S F e σ w.cap w.nonneg u v).checked w d y
  have j : ∀ f : (I → X) → ℝ, mean (draw m S') (fun x => f (view e x)) =
      mean (productLaw S) f := by
    intro f
    rw [mean_project,add_same]
  refine ⟨⟨kernel_values l w.cap u,?_⟩,?_⟩
  · intro f g B h a l₀
    have q := t.kernel.test (fun x => f (view e x)) g B h (fun x => a _) l₀
    rw [←j f,val,←j]
    refine le_trans (le_of_eq ?_) q
    apply mean_eq
    intro x
    rw [star_pad]
  have q := project S' e (fail μ (kernel F) (large μ F b) (tol (2^m) b))
  rw [add_same] at q
  rw [←q]
  refine le_trans (avg_mono _ (fun _ => zero_le_one) ?_) t.lower
  rintro x ⟨a,c⟩
  refine ⟨(large_pad μ F e x w.bpos.le).mpr a,?_⟩
  unfold z
  rw [star_pad]
  exact c

#print axioms mean_project
#print axioms sublist
end Bounds562.Star
