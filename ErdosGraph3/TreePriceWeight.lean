import ErdosGraph3.TreePriceChange

/-!
# An explicit weight for the two colour capacities

The smaller a colour capacity, the more expensive cutting it
down further becomes. The weight is symmetric under exchange of
the two colours.
-/

noncomputable section
namespace Bounds564.Profile
open Real Filter Topology
open scoped Classical

variable {x y t u v p q z w a b d s l ε : ℝ}

variable {A B : ℝ}

variable {i j m n k h : ℕ}

def space (m n : ℕ) := 1 + log m + log n
def gap (m n : ℕ) := log n - log m
def angle (m n : ℕ) := bias (space m n) (gap m n)
def error (m n : ℕ) := width (space m n) (angle m n)
def weight (m n : ℕ) := exp (curve (space m n) (gap m n))

lemma weight_pos (m n : ℕ) : 0 < weight m n := exp_pos _

lemma spacing (p : 0 < m) (q : 0 < n) :
    1 ≤ space m n ∧ |gap m n| ≤ space m n-1 := by
  have a := log_nonneg (by exact_mod_cast p : (1:ℝ) ≤ m)
  have b := log_nonneg (by exact_mod_cast q : (1:ℝ) ≤ n)
  unfold gap space
  rw [abs_le]
  exact ⟨by linarith,by linarith,by linarith⟩

lemma weight_tilt (p : 0 < m) (q : 0 < n) : Tilt (angle m n) (error m n) := by
  obtain ⟨a,b⟩ := spacing p q
  exact parameters a (by linarith only [b])

lemma exchange (m n : ℕ) : weight n m = weight m n ∧
    angle n m = -angle m n ∧ error n m = error m n := by
  have h : space n m = space m n := by unfold space;ring
  have t : gap n m = -gap m n := by unfold gap;ring
  have a : angle n m = -angle m n := by rw [angle,h,t,angle,bias,neg_div,bias]
  exact ⟨by rw [weight,h,t,even_curve,weight],a,by rw [error,h,a,even_width,error]⟩

lemma base_cost (h : 1 ≤ A) (v : |d| ≤ A-1) : 0 ≤ curve A d := by
  have p : 0 < A := by linarith
  have q : d^2 ≤ (A-1)^2 := sq_le_sq.mpr (v.trans (le_abs_self _))
  have l : d^2/(400*A) ≤ (A-1)/400 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [q,h]
  unfold curve
  linarith only [h,l,log_le_sub_one_of_pos p]

lemma one_le_weight (p : 0 < m) (q : 0 < n) : 1 ≤ weight m n := by
  obtain ⟨a,b⟩ := spacing p q
  exact one_le_exp (base_cost a b)

#print axioms weight_tilt
#print axioms exchange
#print axioms one_le_weight
end Bounds564.Profile
