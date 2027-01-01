import ErdosGraph3.TrianglePotentialSum

/-!
# Degree weights for bounded books

For Erdős 159, allow fewer than r common neighbours along
each edge. A length-two walk through a vertex of degree d
then has at least max(d−r,0) ways to end away from the
closed neighbourhood of its start. Adapt Shearer's discrete
recurrence (1991) using exactly this lower bound.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T P Q : Finset V}
  {x y z : V} {k m n d a b r t : ℕ}

def excess (r d : ℕ) : ℝ := ↑(d-r : ℕ)

def den (r d : ℕ) : ℝ := (d:ℝ)+1+d*excess r d

def f (r : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (1 + ↑(n+1:ℕ)*excess r (n+1)*f r n) / den r (n+1)

def slope (r d : ℕ) := f r (d-1) - f r d

lemma excess_nonneg (r d : ℕ) : 0 ≤ excess r d := Nat.cast_nonneg _
lemma excess_zero (p : d ≤ r) : excess r d = 0 := by
  rw [excess,Nat.sub_eq_zero_of_le p,Nat.cast_zero]

lemma excess_eq (p : r ≤ d) : excess r d = (d:ℝ)-r := Nat.cast_sub p

lemma den_pos (r d : ℕ) : 0 < den r d :=
  add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (excess_nonneg _ _))

lemma step (r d : ℕ) :
    den r d * f r d = 1 + d*excess r d*f r (d-1) := by
  cases d with
  | zero => simp [den,f]
  | succ n => rw [f,Nat.add_sub_cancel,mul_div_cancel₀ _ (den_pos _ _).ne']

lemma balance (r d : ℕ) :
    ((d:ℝ)+1)*f r d - d*excess r d*slope r d = 1 := by
  have t := step r d
  unfold den at t
  unfold slope
  linarith only [t]

lemma initial (p : d ≤ r) : ((d:ℝ)+1)*f r d = 1 := by
  simpa only [excess_zero p,mul_zero,zero_mul,sub_zero] using balance r d

lemma positive (r d : ℕ) : 0 < f r d := by
  induction d with
  | zero => simp [f]
  | succ n ih =>
    apply pos_of_mul_pos_right _ (den_pos r (n+1)).le
    rw [step,Nat.add_sub_cancel]
    exact add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (excess_nonneg _ _)) ih.le)

#print axioms step
#print axioms balance
#print axioms initial
#print axioms positive
end Bounds159.Weight
