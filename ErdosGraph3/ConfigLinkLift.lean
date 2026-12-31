import ErdosGraph3.ConfigLinkIterate

/-!
# Erdős 1157: the three-edge variant for all admissible exponents

Transfer arbitrary asymptotic estimates from a lower uniformity.
For three edges the quadratic theorem yields equality in the
sparse configuration threshold whenever 2 ≤ t < r.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

open scoped ENat

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


theorem lift_bound (p : 0 < s) (j : v+u ≤ k)
    (a : ∀ᶠ n : ℕ in atTop, (ex n r v s:ℝ) ≤ c*(n:ℝ)^t) :
    ∀ᶠ n : ℕ in atTop,
      (↑((r+1).ascFactorial u):ℝ) * ex n (r+u) k s ≤ c*(n:ℝ)^(t+u) := by
  filter_upwards [a,eventually_ge_atTop k] with n i m
  have z := (Nat.mul_le_mul_left ((r+1).ascFactorial u) (ex_mono j m p)).trans
    (iterate p (j.trans m) r)
  calc
    _ ≤ (n:ℝ)^u * ex n r v s := by exact_mod_cast z
    _ ≤ (n:ℝ)^u * (c*(n:ℝ)^t) := mul_le_mul_of_nonneg_left i (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem lift_o (p : 0 < s) (j : v+u ≤ k) (a : Vanishes r v s t) :
    Vanishes (r+u) k s (t+u) := by
  rw [vanishes_iff]
  intro ε w
  have q : (1:ℝ) ≤ (r+1).ascFactorial u := by
    exact_mod_cast (Nat.ascFactorial_pos r u)
  filter_upwards [lift_bound p j (vanishes_iff.mp a w)] with n i
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _) q).trans i

lemma rewrite_parameters (p : 2 ≤ t) (q : t ≤ r) (s : ℕ) :
    (r-t+2)+(t-2) = r ∧ (r-t)*s+3+(t-2) = (r-t)*s+t+1 ∧ 2+(t-2) = t := by
  omega

theorem from_quadratic (p : 2 ≤ t) (q : t < r) (b : 3 ≤ s)
    (m : (r-t)*s+t+1 ≤ v) (a : Vanishes (r-t+2) ((r-t)*s+3) s 2) :
    Vanishes r v s t := by
  obtain ⟨h,i,j⟩ := rewrite_parameters p q.le s
  have z := lift_o (by omega : 0 < s) (i.le.trans m) a
  rwa [h,j] at z

theorem three (p : 2 ≤ t) (q : t < r) (m : (r-t)*3+t+1 ≤ v) :
    Vanishes r v 3 t := by
  apply from_quadratic p q le_rfl m
  simpa only [Nat.add_sub_cancel] using vanishes_three (by omega : 3 ≤ r-t+2)

theorem three_threshold (p : 2 ≤ t) (q : t < r) :
    threshold r t 3 = (↑((r-t)*3+t+1 : ℕ) : ℕ∞) :=
  le_antisymm (at_most (three p q le_rfl)) (lower (by decide) q.le)

#print axioms lift_bound
#print axioms lift_o
#print axioms from_quadratic
#print axioms three
#print axioms three_threshold
end Bounds1157.Links
