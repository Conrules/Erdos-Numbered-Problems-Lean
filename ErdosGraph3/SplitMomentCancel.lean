import ErdosGraph3.SplitMomentEvent

/-!
# Cancellation of the small deviation parameter

With r at least m divided by α, the binomial gain cancels
the power α^m from Markov's inequality. The proof includes
zero moment order.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {H : Type} [Fintype H] {m r q : ℕ}

variable {b : H → ℝ} {v : Fin q → H → ℝ} {a d K : ℝ}

theorem cancel_small (u : 0 ≤ a) (h : (m:ℝ) ≤ a*r) :
    1 ≤ ((m+r).choose m : ℝ) * a^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ] at h
    have e : ((m+r+1).choose (m+1) : ℝ) * (m+1:ℝ) =
        (m+r+1:ℝ) * ((m+r).choose m : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq (m+r) m).symm
    have v := ih (by linarith only [h])
    have z : m+1 ≤ a*(m+r+1:ℝ) := by
      linarith only [h,mul_nonneg u (show 0 ≤ (m:ℝ)+1 by positivity)]
    rw [Nat.succ_add,pow_succ]
    apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)+1 by positivity)
    linarith only [mul_le_mul v z (by positivity)
      (show 0 ≤ (((m+r).choose m : ℝ)*a^m) by positivity),congrArg (fun x => x*a^m*a) e]

theorem deviation {B : S → H → ℝ} {V : S → Fin q → H → ℝ} {ρ : S → ℝ} {c : ℝ}
    (e : Even m) (u : 0 ≤ a) (w : 0 ≤ d) (l : 0 ≤ c) (p : ∀ s, 0 ≤ ρ s)
    (t : ∀ s i, 0 ≤ spare (B s) (V s i)) (E : Finset S)
    (j : ∀ s ∈ E, a*c ≤ |joint (B s) (V s)|) (h : ∀ s ∈ E, ∀ i, d ≤ spare (B s) (V s i))
    (k : (m:ℝ) ≤ a*r) (f : (m+r).choose m * |∑ s, ρ s * value m r (B s) (V s)| ≤ K) :
    (∑ s ∈ E, ρ s) * (c^m * (d^r)^q) ≤ K := by
  apply le_trans _ (tail e (mul_nonneg u l) w p t E j h f)
  have z := sum_nonneg (s := E) (fun s _ => p s)
  have g := mul_le_mul_of_nonneg_right (cancel_small u k)
    (show 0 ≤ (∑ s ∈ E, ρ s) * (c^m * (d^r)^q) by positivity)
  rw [mul_pow]
  linarith only [g]

#print axioms cancel_small
#print axioms deviation
end Bounds562.Cubic
