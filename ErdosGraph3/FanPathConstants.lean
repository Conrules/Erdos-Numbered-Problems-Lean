import ErdosGraph3.FanPathQuadratic

/-!
# Explicit constants for the fan

The leading coefficient is (3−√3)/2 for general graphs
and (3−√3)/(2√2) for bipartite graphs. First keep the
trimming threshold as a free parameter.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y z u v w a b c d i j : V} {t q : ℕ} {S R : Finset V}

open Real
variable {n m r p : ℕ} {A B C e : ℝ}

def main := (3-√3)/2

lemma main_range : 0 < main ∧ main < 23/36 := by
  have w := sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)
  have v := sqrt_nonneg 3
  unfold main
  constructor <;> nlinarith

lemma rate_sq : 1584 ≤ rate^2*54 := by
  have w := sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)
  have v := sqrt_nonneg 3
  have z : 17/10 < √3 := by nlinarith
  unfold rate topWeight
  nlinarith

lemma main_eq : rate*main = topWeight := by
  unfold rate main topWeight
  linarith only [sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)]

lemma finish (hp : 0 ≤ A) (hb : 0 ≤ B)
    (h : rate^2 * e^2 ≤ (rate*A)^2 + 1584*B*e) : e ≤ A+54*B := by
  by_contra! bad
  have ep : 0 < e := by linarith
  have pos : 0 < rate^2 := by have := rate_pos; positivity
  have k := mul_le_mul_of_nonneg_right rate_sq (mul_nonneg hb ep.le)
  have q : A^2 < e*(e-54*B) := by
    linarith only [mul_lt_mul_of_pos_right bad ep,mul_le_mul_of_nonneg_left bad.le hp,
      mul_nonneg hp hb]
  linarith only [h,k,mul_lt_mul_of_pos_left q pos]

theorem trimmed_bound (tid : Tidy G t) (no : ¬fan ⊑ G) :
    (G.edgeSet.ncard:ℝ) ≤ main*Fintype.card V*√(Fintype.card V) +
      54*(t*Fintype.card V) := by
  have := main_range.1
  apply finish (by positivity) (by positivity)
  rw [← mul_assoc,← mul_assoc,main_eq,mul_pow,mul_pow,top_bounds.2.2,
    sq_sqrt (by positivity)]
  exact (quadratic tid no).trans_eq (by ring)

theorem trimmed_bipartite (tid : Tidy G t) (no : ¬fan ⊑ G) (h : G.IsBipartite) :
    (G.edgeSet.ncard:ℝ) ≤ main/√2*Fintype.card V*√(Fintype.card V) +
      54*(t*Fintype.card V) := by
  have := main_range.1
  apply finish (by positivity) (by positivity)
  rw [← mul_assoc,← mul_assoc,← mul_div_assoc,main_eq,mul_pow,mul_pow,div_pow,
    top_bounds.2.2,sq_sqrt (by norm_num),sq_sqrt (by positivity)]
  exact (bipartite_sq tid no h).trans_eq (by ring)

#print axioms main_range
#print axioms rate_sq
#print axioms trimmed_bound
#print axioms trimmed_bipartite
end Bounds766.Fan
