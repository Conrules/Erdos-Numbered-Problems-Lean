import ErdosGraph3.PairStarOffset

/-!
# Signed control for a block of arbitrary length

Both blocks fit separately in k = 2^m slots. The price uses
n = 2k and the tolerance is (2n² + 3)b. Either block can
be empty. The mask may depend on all of the old leaves and
the centre, and the degree gates are only in one direction.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I]

variable {J : Type} [Fintype J] [DecidableEq J]

lemma signed_errors (n : ℕ) (R : ℝ) :
    2*exp (-reserve n R) + (n-1:ℝ)*(4*exp (-reserve n R)) ≤ exp (-R) := by
  have a : (4:ℝ) ≤ exp 4 := by linarith only [add_one_le_exp 4]
  have t := add_one_le_exp (n:ℝ)
  have e : 2+((n:ℝ)-1)*4 ≤ exp (n+4) := by
    rw [exp_add]
    nlinarith only [a,t,Nat.cast_nonneg (α := ℝ) n]
  have l := mul_le_mul_of_nonneg_right e (exp_pos (-reserve n R)).le
  rw [←exp_add,show n+4+ -reserve n R = -R by unfold reserve; ring] at l
  linarith only [l]

theorem signed_total (w : Range n L δ b) (g : 1 ≤ n) (y : budget n L b R ≤ H) :
    2*noise n L H b + (n-1:ℝ)*unitError n (power n R) L H b ≤ exp (-R) := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast g
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (upper_error w.bpos w.small w.cap y) (by norm_num))
    (mul_le_mul_of_nonneg_left (unit_small w.bpos w.cap y g)
      (sub_nonneg.mpr a))).trans (signed_errors n R)

theorem marked (μ : Law V) (S : I → Law X) (T : J → Law Y) (σ : Law X) (τ : Law Y)
    (F : I → X → V → ℝ) (G : J → Y → V → ℝ)
    (i : Fintype.card I ≤ 2^m) (j : Fintype.card J ≤ 2^m)
    (w : Range (2^m+2^m) L δ b) (y : budget (2^m+2^m) L b R ≤ H)
    (u : ∀ i x v, 0 ≤ F i x v ∧ F i x v ≤ exp L)
    (v : ∀ i, Rectangle μ (S i) (F i) (1+δ) (exp (-H)))
    (u' : ∀ j x v, 0 ≤ G j x v ∧ G j x v ≤ exp L)
    (v' : ∀ j, Rectangle μ (T j) (G j) (1+δ) (exp (-H)))
    (D : (I → X) → V → ℝ) (l : ∀ x t, |D x t| ≤ kernel F x t) :
    pr ((productLaw S).prod (productLaw T))
      (jump μ D (kernel G) (large μ F b) (large μ G b) (tol (2^m+2^m) b + 4*b)) ≤
        exp (-R) := by
  have d := power_odd (2^m+2^m) R
  have a := sublist μ S F σ i w d (by omega) u v
  have c := sublist μ T G τ j w d (by omega) u' v'
  have h : 1 ≤ 2^m := Nat.one_le_two_pow
  exact (a.increment w d h c l).trans (signed_total w (by omega) y)

#print axioms signed_total
#print axioms marked
end Bounds562.Star
