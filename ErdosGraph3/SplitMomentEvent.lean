import ErdosGraph3.SplitMomentInput

/-!
# A tail estimate for joint differences

On a set with large joint difference and large individual
half-sums, the even moment has a pointwise lower bound. This
step still works for an arbitrary number of factors.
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

theorem spare_nn (p : ∀ h, 0 ≤ b h) (t : ∀ i h, 0 ≤ v i h) (i : Fin q) :
    0 ≤ spare b (v i) :=
  sum_nonneg fun h _ => mul_nonneg (p h)
    (div_nonneg (add_nonneg (t i h) zero_le_one) (by norm_num))

theorem value_nn (e : Even m) (p : ∀ i, 0 ≤ spare b (v i)) (r : ℕ) :
    0 ≤ value m r b v :=
  mul_nonneg (e.pow_nonneg _) (prod_nonneg fun i _ => pow_nonneg (p i) _)

theorem value_ge (e : Even m) (u : 0 ≤ a) (w : 0 ≤ d)
    (j : a ≤ |joint b v|) (h : ∀ i, d ≤ spare b (v i)) (r : ℕ) :
    a^m * (d^r)^q ≤ value m r b v := by
  have g : a^m ≤ joint b v ^ m := by
    simpa only [e.pow_abs] using pow_le_pow_left₀ u j m
  have f := prod_le_prod (s := (univ : Finset (Fin q)))
    (fun _ _ => pow_nonneg w r) (fun i _ => pow_le_pow_left₀ w (h i) r)
  rw [prod_const,card_univ,Fintype.card_fin] at f
  exact mul_le_mul g f (by positivity) (e.pow_nonneg _)

theorem tail {B : S → H → ℝ} {V : S → Fin q → H → ℝ} {ρ : S → ℝ}
    (e : Even m) (u : 0 ≤ a) (w : 0 ≤ d) (p : ∀ s, 0 ≤ ρ s)
    (t : ∀ s i, 0 ≤ spare (B s) (V s i)) (E : Finset S)
    (j : ∀ s ∈ E, a ≤ |joint (B s) (V s)|) (h : ∀ s ∈ E, ∀ i, d ≤ spare (B s) (V s i))
    (f : (m+r).choose m * |∑ s, ρ s * value m r (B s) (V s)| ≤ K) :
    (m+r).choose m * ((∑ s ∈ E, ρ s) * (a^m * (d^r)^q)) ≤ K := by
  refine le_trans ?_ f
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.sum_mul]
  apply le_trans _ (le_abs_self _)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ E)
    (fun s _ _ => mul_nonneg (p s) (value_nn e (t s) r)))
  exact sum_le_sum fun s b => mul_le_mul_of_nonneg_left
    (value_ge e u w (j s b) (h s b) r) (p s)

#print axioms value_ge
#print axioms tail
end Bounds562.Cubic
