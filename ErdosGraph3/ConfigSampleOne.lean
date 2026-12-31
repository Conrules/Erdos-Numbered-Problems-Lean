import ErdosGraph3.ConfigSampleBoundary

/-!
# The exact threshold for o(n)

For every smaller forbidden support a matching still
gives linearly many edges. At rs vertices at most s−1
edges can occur once n ≥ rs.
-/

noncomputable section
namespace Bounds1157.Sample
open Finset Filter Bounds766
open scoped Classical

open scoped ENat

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t v : ℕ} {ε c p : ℝ}

lemma bounded (r : ℕ) (q : 2 ≤ s) (y : 1 ≤ t) : Vanishes r (r*s) s t := by
  rw [vanishes_iff]
  intro ε u
  obtain ⟨N,l⟩ := exists_nat_gt ((s:ℝ)/ε)
  filter_upwards [eventually_ge_atTop (r*s),eventually_ge_atTop 1,eventually_ge_atTop N]
    with n p w j
  have i : ex n r (r*s) s ≤ s := by
    rw [many_vertices le_rfl p (by omega)]
    omega
  have z := (div_lt_iff₀ u).mp (l.trans_le (Nat.cast_le.mpr j))
  have a := pow_le_pow_right₀ (by exact_mod_cast w : (1:ℝ) ≤ n) y
  rw [pow_one] at a
  exact (Nat.cast_le.mpr i).trans (by linarith only [z,mul_le_mul_of_nonneg_left a u.le])

lemma matching (r m : ℕ) (p : 2 ≤ r) (i : 0 < m) (q : 2 ≤ s) (w : v < r*s)
    (y : r*s ≤ r*m) : m ≤ ex (r*m) r v s := by
  have a : (r-1)*m+m ≤ r*m := by
    have := Nat.le_mul_of_pos_left m (show 0 < r by omega)
    rw [Nat.sub_mul,one_mul]; omega
  have b : (r-1)*s+(s-1)+1 = r*s := by
    have := Nat.le_mul_of_pos_left s (show 0 < r by omega)
    rw [Nat.sub_mul,one_mul]
    omega
  have z := build (h := r-1) (s := s) (d := 1) (b := 0) (a := s-1)
    (by omega) a i (by simp) (by simp; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at z
  exact z.trans (ex_mono (by omega) (by omega) (by omega))

theorem linear_threshold (p : 2 ≤ r) (q : 2 ≤ s) :
    threshold r 1 s = (↑(r*s : ℕ) : ℕ∞) := by
  refine le_antisymm (at_most (bounded r q le_rfl)) ?_
  refine le_iInf fun v => le_iInf fun w => ?_
  have d : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  suffices r*s ≤ v by exact_mod_cast this
  by_contra! a
  obtain ⟨N,t⟩ := eventually_atTop.1 (vanishes_iff.mp w
    (by positivity : 0 < 1/(2*(r:ℝ))))
  let m := N+s
  have j : s ≤ m := Nat.le_add_left _ _
  have b := Nat.le_mul_of_pos_left m (show 0 < r by omega)
  have k := matching r m p (by omega) q a (Nat.mul_le_mul_left _ j)
  have u := t (r*m) (by unfold m at *; omega)
  rw [pow_one,Nat.cast_mul,show 1/(2*(r:ℝ))*(r*m) = (m:ℝ)/2 by field_simp] at u
  have h : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  linarith only [u,h,(show (m:ℝ) ≤ ex (r*m) r v s by exact_mod_cast k)]

#print axioms bounded
#print axioms matching
#print axioms linear_threshold
end Bounds1157.Sample
