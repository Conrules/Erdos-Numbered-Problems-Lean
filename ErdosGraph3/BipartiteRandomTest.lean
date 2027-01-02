import ErdosGraph3.BipartiteRandomLower
import Mathlib.Data.Nat.Choose.Bounds

/-!
# A binomial generating function test for Erdős 558

For any z ≥ 0 the finite test gives a rigorous lower bound.
Strict inequality in the favourable direction suffices.
All colour and part counts can vary simultaneously.
-/

noncomputable section
namespace Bounds558.Sample
open Finset SimpleGraph Real
open scoped Classical

variable {V I E : Type} {A B : Finset V} {n m k s t j : ℕ} {z x y a b c : ℝ}

open Moment (R forced)

lemma aggregate [Fintype V] [Fintype I] [Nonempty I]
    (g : ∀ f : Paint V I, (1+z)^t ≤ score s z f) (p : 0 ≤ z) :
    (1+z)^t ≤ (Fintype.card I:ℝ)*(Fintype.card V).choose s*
      (1+z/(Fintype.card I:ℝ)^s)^(Fintype.card V - s) := by
  have r := sum_le_sum (s := univ) (fun f _ => g f)
  rw [sum_const,card_univ,nsmul_eq_mul] at r
  have u := r.trans (estimate p s)
  have b : (0:ℝ) < Fintype.card (Paint V I) := by exact_mod_cast Fintype.card_pos
  exact le_of_mul_le_mul_left u b

theorem test (h : Forces k s t n) (a : 1 ≤ k) (p : 0 ≤ z) :
    (1+z)^t ≤ (k:ℝ)*n.choose s*(1+z/(k:ℝ)^s)^(n-s) := by
  let : Nonempty (Fin k) := ⟨⟨0,a⟩⟩
  simpa only [Fintype.card_fin] using aggregate (forced_score h p) p

theorem lower (a : 1 ≤ k) (b : 1 ≤ s) (c : 1 ≤ t) (p : 0 ≤ z)
    (w : (k:ℝ)*n.choose s*(1+z/(k:ℝ)^s)^(n-s) < (1+z)^t) : n < R k s t := by
  by_contra! d
  apply w.not_ge
  refine (test (forced a b c) a p).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.choose_le_choose s d)) (by positivity))
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (Nat.sub_le_sub_right d s))
    (by positivity) (by positivity)

theorem simple (h : Forces k s t n) (a : 1 ≤ k) (p : 0 ≤ z) :
    (1+z)^t ≤ (k:ℝ)*n^s*(1+z/(k:ℝ)^s)^n := by
  refine (test h a p).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_pow n s)
    (by positivity)) (pow_le_pow_right₀ (le_add_of_nonneg_right
      (by positivity)) (Nat.sub_le _ _)) (by positivity) (by positivity)

#print axioms test
#print axioms lower
#print axioms simple
end Bounds558.Sample
