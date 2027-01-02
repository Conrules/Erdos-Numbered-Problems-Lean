import ErdosGraph3.SplitAttachRefresh

/-!
# A uniform rectangle estimate after changing a leaf distribution

The logarithmic likelihood allowance is subtracted from the sharp
exponent. The multiplicative constant need not change and zero atoms
are allowed. This gives a uniform test for every allowed leaf law.
-/

noncomputable section
namespace Bounds562.Star.Attach
open Finset SimpleGraph Real
open scoped Classical

open Split Copies

variable {X V J Y : Type} [Fintype X] [Fintype V] [Fintype J] [Fintype Y]
  {μ : Law V} {σ : Law X} {a b c d e M H R L η ε δ : ℝ} {n k : ℕ}
  {F : X → V → ℝ} {P : X → Prop} {B : J → X → V → Prop}

variable {ξ : Law X}

def likelihood (ξ σ : Law X) (R : ℝ) (x : X) := ξ x / (exp R * σ x)

theorem like_le (h : Dom R ξ σ) (x : X) :
    0 ≤ likelihood ξ σ R x ∧ likelihood ξ σ R x ≤ 1 := by
  refine ⟨div_nonneg (ξ.pos x) (mul_nonneg (exp_pos _).le (σ.pos x)),?_⟩
  rcases (σ.pos x).eq_or_lt with w|w
  · simp [likelihood,← w]
  exact (div_le_iff₀ (mul_pos (exp_pos _) w)).mpr (by simpa using h x)

theorem like_eq (h : Dom R ξ σ) (x : X) : exp R * (σ x * likelihood ξ σ R x) = ξ x := by
  rcases (σ.pos x).eq_or_lt with w|w
  · have v := h x
    rw [← w,mul_zero] at v
    rw [← w,zero_mul,mul_zero]
    exact (ξ.pos x).antisymm v
  rw [← mul_assoc,likelihood,mul_div_cancel₀ _ (mul_pos (exp_pos _) w).ne']

theorem like_mean (h : Dom R ξ σ) (f : X → ℝ) :
    exp R * mean σ (fun x => likelihood ξ σ R x * f x) = mean ξ f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by rw [← mul_assoc,← mul_assoc,mul_assoc (exp R) (σ x),like_eq h]

theorem change (t : Rectangle μ σ F c (exp (-(H+R)))) (h : Dom R ξ σ) :
    Rectangle μ ξ F c (exp (-H)) := by
  apply Test.rectangle
  intro f g B b pf pg
  let u x := likelihood ξ σ R x * f x
  have up (x : X) : 0 ≤ u x ∧ u x ≤ 1 :=
    ⟨mul_nonneg (like_le h x).1 (pf x).1,
      mul_le_one₀ (like_le h x).2 (pf x).1 (pf x).2⟩
  have w := mul_le_mul_of_nonneg_left (t.test u g B b up pg) (exp_pos R).le
  have j : exp R * val μ σ F u g = val μ ξ F f g := by
    unfold val u
    simp_rw [mul_assoc]
    exact like_mean h _
  have l : exp R * mean σ u = mean ξ f := like_mean h f
  have a : exp R * exp (-(H+R)) = exp (-H) := by rw [← exp_add]; ring_nf
  rw [j] at w
  rw [← l,← a]
  linarith only [w]

#print axioms change
end Bounds562.Star.Attach
