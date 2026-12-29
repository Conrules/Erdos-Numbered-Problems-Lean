import ErdosGraph3.RareIterTarget

/-!
# Removing the separate degree ceiling

Take e=d. If the iterated logarithm is at most 16, the former
11/15 result suffices. For larger values the new inequality
implies the outer degree ceiling by itself.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {X r p q β u γ : ℝ} {d e z : ℕ}

lemma gain_large (one : 1 ≤ X) (big : 16 < gain X) :
    2048 * gain X ≤ log X := by
  have lp := log_nonneg one
  have t : (0:ℝ) < (1 + log X)/2^15 := by positivity
  have e := log_le_sub_one_of_pos t
  rw [log_div (by positivity) (by positivity),log_pow] at e
  unfold gain at *
  norm_num at e
  linarith only [e,big,log_two]

lemma iter_alternative (one : 1 ≤ X)
    (lim : (2:ℝ)^256*(d:ℝ)^15 ≤ X^6*(log X)^11*(gain X)^4) :
    (2:ℝ)^240*(d:ℝ)^15 ≤ X^6*(log X)^11 ∨
    (2:ℝ)^100*(d:ℝ)^5 ≤ X^2*(log X)^5 := by
  have v := gain_nonneg one
  have l := log_nonneg one
  have y := mul_nonneg (pow_nonneg (zero_le_one.trans one) 6) (pow_nonneg l 11)
  rcases le_or_gt (gain X) 16 with a|a
  · have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v a 4) y
    exact Or.inl (by linarith only [lim,b])
  have c := pow_le_pow_left₀ (mul_nonneg (by norm_num) v) (gain_large one a) 4
  right
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (mul_nonneg (sq_nonneg _) (pow_nonneg l 5))
  linarith only [lim,mul_le_mul_of_nonneg_left c y]

variable {V : Type} {W : Type*} {N : ℕ}

variable [Fintype V] [Fintype W]

theorem erdos_567_h5_iter_general (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (eq : Fintype.card V = N) (pos : 0 < N)
    (active : ∀ x, ∃ y, H.Adj x y) (edges : 73728*#H.edgeFinset ≤ N)
    (low : Degenerate H univ d)
    (lim : (2:ℝ)^256*(d:ℝ)^15 ≤ (N:ℝ)^6*(log N)^11*(gain N)^4) :
    H5 ⊑ G ∨ H ⊑ Gᶜ := by
  rcases iter_alternative (by exact_mod_cast pos) lim with old|cap
  · exact erdos_567_h5_rare G H eq pos active edges low old
  refine erdos_567_h5_iter_mixed G H eq pos active edges low
    (low.restrict (filter_subset _ _)) cap ?_
  rw [mul_assoc,← pow_add]
  exact lim

#print axioms gain_large
#print axioms iter_alternative
#print axioms erdos_567_h5_iter_general
end Bounds567.Packing.Rare
