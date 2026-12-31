import ErdosGraph3.ShadowGoodmanSign

/-!
# Adding one row: a variance bound with no divisors

The target is k times the mixed product. We approximate
it by the vertex count times a sum of k sampled rows.
One more sample raises the pointwise mean squared error
by at most the square of the vertex count.
-/

noncomputable section
namespace Bounds1178.Goodman
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z i : V}
  {L s : ℝ} {A B : Finset V} {g : V → V → ℝ} {k : ℕ}

abbrev size (V : Type*) [Fintype V] : ℝ := Fintype.card V

lemma variance (f : V → ℝ) (h : ∀ i, (f i)^2 ≤ 1) (a : ℝ) :
    ∑ i, (a + size V*f i - ∑ x, f x)^2 ≤ ∑ _ : V, (a^2 + (size V)^2) := by
  let d := ∑ i, f i
  have t (i : V) :
      (a + size V*f i - d)^2 ≤ (a-d)^2 + 2*size V*(a-d)*f i + (size V)^2 := by
    linarith only [mul_le_mul_of_nonneg_left (h i) (sq_nonneg (size V))]
  apply (sum_le_sum (s := univ) (fun i _ => t i)).trans
  simp only [sum_add_distrib, ← mul_sum, sum_const,card_univ,nsmul_eq_mul]
  have q : 0 ≤ (size V)*d^2 := by unfold size; positivity
  dsimp only [d,size] at *
  linarith only [q]

lemma cycle_sum (f : V → V → V → ℝ) :
    ∑ x, ∑ y, ∑ z, f x y z = ∑ y, ∑ z, ∑ x, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def step (G : SimpleGraph V) (g : V → V → ℝ) (i y z : V) : ℝ :=
  g y z + row G i y z

def err (G : SimpleGraph V) (k : ℕ) (g : V → V → ℝ) (y z : V) :=
  size V*g y z - k*diff G y z

lemma row_variance (G : SimpleGraph V) (k : ℕ) (g : V → V → ℝ) (y z : V) :
    ∑ i, (err G (k+1) (step G g i) y z)^2 ≤
      ∑ _ : V, ((err G k g y z)^2 + (size V)^2) := by
  have h (i : V) : (row G i y z)^2 ≤ 1 := by
    rw [← sq_abs, row, abs_mul,sign_abs,mul_one,unitAt]
    split <;> norm_num
  refine le_trans ?_ (variance (fun i => row G i y z) h (err G k g y z))
  exact le_of_eq (sum_congr rfl fun i _ => by
    dsimp only [err,step,diff]
    push_cast
    ring)

#print axioms variance
#print axioms cycle_sum
#print axioms row_variance
end Bounds1178.Goodman
