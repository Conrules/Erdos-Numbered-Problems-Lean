import ErdosGraph3.PairStarTails

/-!
# Charging one lower deviation to three upper estimates

The two diagonal estimates use independent copies of each
input block. They come from the same one-sided test as the
cross estimate. An odd Gram moment combines all three.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {F : X → V → ℝ} {G : Y → V → ℝ} {f : X → ℝ} {g : Y → ℝ}

structure Bound (μ : Law V) (σ : Law X) (τ : Law Y)
    (F : X → V → ℝ) (G : Y → V → ℝ) (b M η : ℝ) : Prop where
  cap : ∀ s, z μ (join F G) s ≤ M
  tail : pr (σ.prod τ) (high μ (join F G) b) ≤ η

def bill (p : ℕ) (a b M η : ℝ) := (2*a+b)^p + (M+1)^p * η

theorem moment_charge (e : Odd p) (u : 0 ≤ a) (v : 0 ≤ b) (w : 0 ≤ M)
    (f₀ : ∀ x, 0 ≤ z μ F x) (g₀ : ∀ y, 0 ≤ z μ G y) (d : Bound μ σ τ F G b M η) :
    moment p μ σ τ F G (floorMask μ F a) (floorMask μ G a) +
      (2*a+3*b)^p * pr (σ.prod τ) (dip μ F G a b) ≤ bill p a b M η := by
  have l : (2*a+b)^p + (M+1)^p * pr (σ.prod τ) (high μ (join F G) b) ≤ bill p a b M η :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left d.tail (by positivity))
  apply le_trans _ l
  rw [moment,event,event,←left,←left,←mean_add]
  conv_rhs => lhs; rw [←mean_const (σ.prod τ) ((2*a+b)^p)]
  rw [←mean_add]
  apply mean_mono
  rintro ⟨x,y⟩
  rw [center]
  exact exact_tail _ _ _ (f₀ x) (g₀ y) (d.cap (x,y)) w u v e

lemma self_moment (e : Odd p) (u : 0 ≤ a) (v : 0 ≤ b) (w : 0 ≤ M)
    (f₀ : ∀ x, 0 ≤ z μ F x) (d : Bound μ σ σ F F b M η) :
    moment p μ σ σ F F (floorMask μ F a) (floorMask μ F a) ≤ bill p a b M η := by
  apply le_trans _ (moment_charge e u v w f₀ f₀ d)
  rw [event]
  exact le_add_of_nonneg_right
    (mul_nonneg (by positivity) (mean_nonneg _ (fun _ => ind_pos _)))

theorem odds (e : Odd p) (u : 0 ≤ a) (v : 0 < b) (w : 0 ≤ M)
    (f₀ : ∀ x, 0 ≤ z μ F x) (g₀ : ∀ y, 0 ≤ z μ G y)
    (d : Bound μ σ τ F G b M η)
    (d₁ : Bound μ σ σ F F b M η) (d₂ : Bound μ τ τ G G b M η) :
    pr (σ.prod τ) (dip μ F G a b) ≤
      2*(((2*a+b)/(2*a+3*b))^p + ((M+1)/(2*a+3*b))^p*η) := by
  have l := mixed (self_moment e u v.le w f₀ d₁) (self_moment e u v.le w g₀ d₂)
  have g := moment_charge e u v.le w f₀ g₀ d
  have k : 0 < (2*a+3*b)^p := by positivity
  rw [div_pow,div_pow,div_mul_eq_mul_div,←add_div,←mul_div_assoc,le_div_iff₀ k]
  unfold bill at *
  linarith only [l,g]

#print axioms moment_charge
#print axioms self_moment
#print axioms odds
end Bounds562.Star
