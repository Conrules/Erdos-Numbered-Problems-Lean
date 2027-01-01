import ErdosGraph3.SplitTrialCriterion

/-!
# Removing all pair weights from an obstruction

Choose the admissible family containing only constant unit
kernels. Changed marginal laws on a k-level block cost at
most 2^k times the one-coordinate log allowance.
-/

noncomputable section
namespace Bounds562.Trial
open Finset Real Split Bounds562.Star Bounds562.Star.Screen Game.Site
open scoped Classical

open Early

variable {X : Type} [Fintype X] {σ μ : Law X}
  {Γ : Finset (SimpleGraph X)} {f : Finset X → Bool}
  {i s j n C N t q : ℕ} {M r h a b : ℝ}
  {P : Plan s M} {F : Family X M}

def plain (X : Type) [Fintype X] (h : 0 ≤ M) : Family X M where
  allowed _ _ _ K := ∀ x y, K x y = 1
  one := fun _ _ _ _ _ => rfl
  up := fun _ x => x
  bound := by
    intro d σ ρ k u x y
    rw [u]
    exact ⟨zero_le_one,one_le_exp h⟩

lemma ones {h : 0 ≤ M} {T : Laws X i} {W : Block X i → ℝ}
    (w : Bundle (plain X h) a i T W) : ∀ x, W x = 1 := by
  induction i with
  | zero => exact w
  | succ i ih =>
    obtain ⟨l,u,k,v,j,⟨K,t,e⟩,g⟩ := w
    rintro ⟨x,y⟩
    have z : ∀ b m p q, K b m p q = 1 := fun b m => t b m
    simp only [g,ih v,ih j,e,z,prod_const_one,mul_one]

def repeatLaw (μ : Law X) (i : ℕ) := pack i (fun _ => μ)

lemma repeat_fits (μ : Law X) (h : 0 ≤ r) (i : ℕ) : Fits r μ i (repeatLaw μ i) := by
  intro j
  rw [repeatLaw,unpack]
  exact Dom.refl μ h

lemma fits_products {T V : Laws X i} (u : ∀ k, Dom r (entry i T k) (entry i V k)) :
    Dom (2^i*r) (draw i T) (draw i V) := by
  induction i with
  | zero =>
    rw [pow_zero,one_mul]
    exact u ()
  | succ i ih =>
    have p : Dom (2^i*r) (draw i (Prod.fst T)) (draw i (Prod.fst V)) :=
      ih fun k => u (Sum.inl k)
    have q : Dom (2^i*r) (draw i (Prod.snd T)) (draw i (Prod.snd V)) :=
      ih fun k => u (Sum.inr k)
    rintro ⟨x,y⟩
    simp only [draw,Law.prod]
    rw [pow_succ',mul_assoc,two_mul,exp_add]
    exact (mul_le_mul (p x) (q y) (Law.pos _ _)
      (mul_nonneg (exp_pos _).le (Law.pos _ _))).trans (le_of_eq (by ring))

#print axioms ones
#print axioms fits_products
end Bounds562.Trial
