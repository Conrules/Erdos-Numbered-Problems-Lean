import ErdosGraph3.TreePriceBranches

/-!
# A comparison function for the tree recurrence

Here A is one plus the logarithm of the product of the capacities,
and d is the signed difference of their logarithms. The penalty
for imbalance is quadratic. The final logarithm is the saving on
the diagonal.
-/

noncomputable section
namespace Bounds564.Profile
open Real Filter Topology
open scoped Classical

variable {x y t u v p q z w a b d s l ε : ℝ}

variable {A B : ℝ}

def curve (A d : ℝ) := A-1 - d^2/(400*A) - log A/100000

def bias (A d : ℝ) := d/(200*A)

def width (A z : ℝ) := z^2 + 1/(100000*A)

lemma even_curve (A d : ℝ) : curve A (-d) = curve A d := by
  rw [curve,curve,neg_sq]

lemma even_width (A z : ℝ) : width A (-z) = width A z := by
  rw [width,width,neg_sq]

theorem parameters (p : 1 ≤ A) (q : |d| ≤ A) : Tilt (bias A d) (width A (bias A d)) := by
  have l : 0 < A := by linarith
  have s : |bias A d| ≤ 1/200 := by
    rw [bias,abs_div,abs_of_pos (by positivity : 0 < 200*A),div_le_iff₀ (by positivity)]
    linarith only [q]
  have t : (bias A d)^2 ≤ (1/200:ℝ)^2 :=
    sq_le_sq.mpr (s.trans (le_abs_self _))
  have v : 1/(100000*A) ≤ 1/100000 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold width
  exact ⟨s,by positivity,by linarith only [v,t],le_add_of_nonneg_right (by positivity)⟩

lemma difference (p : 0 < A) (q : 0 < A-l) (d : ℝ) :
    curve (A-l) (d+l) - curve A d =
      -(1+bias A d+100*(bias A d)^2)*l + (log A - log (A-l))/100000 -
        (1+200*bias A d)^2*l^2 / (400*(A-l)) := by
  unfold curve bias
  field_simp
  ring

theorem change_bound (p : 0 < A) (q : 0 < A-l) (d : ℝ) :
    curve (A-l) (d+l) - curve A d ≤
      -(1+bias A d+100*(bias A d)^2)*l +
        (1/100000-(1+200*bias A d)^2*l/400)*l/(A-l) := by
  rw [difference p q]
  have a := increment q p
  apply le_of_mul_le_mul_left _ q
  field_simp
  linarith only [a]

#print axioms parameters
#print axioms difference
#print axioms change_bound
end Bounds564.Profile
