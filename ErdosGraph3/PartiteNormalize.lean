import ErdosGraph3.PartiteWeight

/-!
# Root recurrence for the normalized edge count

The mass at uniformity t is t! times the edge count divided
by n^t. A step takes an r-th root and adds (r−1)/n.
-/

noncomputable section
namespace Bounds1158
open Finset Filter Bounds1157 Bounds1157.Links
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n r s t u v : ℕ} {ε δ C : ℝ}


def mass (n t m : ℕ) := ((t.factorial:ℝ) * m) / (n:ℝ)^t

def shift (n r : ℕ) := (↑(r-1 : ℕ) : ℝ) / n

lemma mass_nonneg (n t m : ℕ) : 0 ≤ mass n t m := by unfold mass; positivity

lemma shift_nonneg (n r : ℕ) : 0 ≤ shift n r := by unfold shift; positivity

lemma split_mass (h : 0 < n) (t r m : ℕ) :
    mass n (t+1) m ≤ shift n r + (surplus n t r m:ℝ)/(n:ℝ)^(t+1) := by
  have z : (t+1).factorial * m ≤ n^t * (r-1) + surplus n t r m := by
    unfold surplus
    omega
  have j : ((t+1).factorial:ℝ) * m ≤ (n:ℝ)^t * ↑(r-1 : ℕ) + surplus n t r m := by
    exact_mod_cast z
  unfold mass shift
  rw [pow_succ]
  exact (div_le_div_of_nonneg_right j (by positivity)).trans_eq (by
    rw [add_div,mul_div_mul_left _ _ (by positivity : (n:ℝ)^t ≠ 0)])

theorem normalize (h : 0 < n) (p : 0 < r)
    (i : (surplus n t r m)^r ≤ (n^t)^(r-1) * (n^r * (t.factorial*b))) :
    mass n (t+1) m ≤ shift n r + (mass n t b)^((r:ℝ)⁻¹) := by
  apply (split_mass h t r m).trans
  apply add_le_add_right
  rw [Real.le_rpow_inv_iff_of_pos (by positivity) (mass_nonneg ..) (by positivity),
    Real.rpow_natCast,mass,div_pow,pow_succ (n:ℝ) t,mul_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have a : (surplus n t r m:ℝ)^r ≤ ((n:ℝ)^t)^(r-1)*((n:ℝ)^r*(t.factorial*b)) := by
    exact_mod_cast i
  refine (mul_le_mul_of_nonneg_right a (by positivity)).trans_eq ?_
  rw [show ((n:ℝ)^t)^r = ((n:ℝ)^t)^(r-1)*(n:ℝ)^t by
    rw [← pow_succ,Nat.sub_add_cancel p]]
  ring

theorem mass_step (h : 0 < n) (p : 0 < r) (t : ℕ) :
    mass n (t+1) (boxNumber n (t+1) r) ≤
      shift n r + (mass n t (boxNumber n t r))^((r:ℝ)⁻¹) :=
  normalize h p (same_order p n t)

#print axioms split_mass
#print axioms normalize
#print axioms mass_step
end Bounds1158
