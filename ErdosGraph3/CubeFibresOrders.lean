import ErdosGraph3.CubeFibresComparison

/-!
# The rounded orders and a two-term lower bound for the cube

At the displayed orders the positive term of order N^(5/4)
has coefficient greater than 0.038. The finite loss is at most
3N. The leading coefficient is the optimized constant in the
mixed replacement bound.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

open Real
variable {p n m : ℕ} {c : ℝ}

def halfWidth (p : ℕ) := ⌊alpha*p/2⌋₊
def sizeAt (p : ℕ) := 2*p^4 + (2*halfWidth p)*p^3

lemma rounding (p : ℕ) : 2*(halfWidth p:ℝ) ≤ alpha*p ∧ alpha*p < 2*(halfWidth p:ℝ)+2 := by
  have := alpha_range.1
  unfold halfWidth
  constructor <;> linarith only [Nat.floor_le (show 0 ≤ alpha*p/2 by positivity),
    Nat.lt_floor_add_one (alpha*p/2)]

lemma fits (h : 7 ≤ p) : 0 < halfWidth p ∧ 2*halfWidth p < p := by
  have e : 7 ≤ (p:ℝ) := by exact_mod_cast h
  have w : (0:ℝ) < p := by linarith
  obtain ⟨i,j⟩ := rounding p
  have a := mul_lt_mul_of_pos_right alpha_bounds.1 w
  have b := mul_lt_mul_of_pos_right alpha_range.2 w
  exact_mod_cast (show 0 < (halfWidth p:ℝ) ∧ 2*(halfWidth p:ℝ) < p by
    constructor <;> linarith)

lemma order_low (p : ℕ) : p^4 ≤ sizeAt p := by unfold sizeAt; omega

lemma size_formula (p : ℕ) :
    (sizeAt p:ℝ) = 2*(p:ℝ)^4 + (2*halfWidth p)*(p:ℝ)^3 := by
  unfold sizeAt
  push_cast
  rfl

lemma size_sandwich (p : ℕ) :
    (sizeAt p:ℝ) ≤ (2+alpha)*(p:ℝ)^4 ∧
    (2+alpha)*(p:ℝ)^4 ≤ sizeAt p + 2*(p:ℝ)^3 := by
  rw [size_formula]
  have i := mul_le_mul_of_nonneg_right (rounding p).1 (show 0 ≤ (p:ℝ)^3 by positivity)
  have j := mul_le_mul_of_nonneg_right (rounding p).2.le (show 0 ≤ (p:ℝ)^3 by positivity)
  constructor <;> linarith only [i,j]

theorem two_term (hp : p.Prime) (h : p % 8 = 3) (w : 7 ≤ p) :
    lead*sizeAt p*√(sizeAt p) + nextTerm*sizeAt p*√(√(sizeAt p)) ≤
      (extremalNumber (sizeAt p) Q3:ℝ) + 3*sizeAt p := by
  obtain ⟨u,v⟩ := fits w
  have e := rounding p
  apply compare (by exact_mod_cast (show 1 ≤ p by omega) : (1:ℝ) ≤ p)
    (by positivity) e.1 e.2.le (size_formula p)
  exact_mod_cast construction hp h u v

#print axioms fits
#print axioms size_sandwich
#print axioms two_term
end Bounds576
