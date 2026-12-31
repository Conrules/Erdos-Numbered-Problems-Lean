import ErdosGraph3.PartiteBase

/-!
# A logarithmic improvement on the deletion exponent

For t,r ≥ 2 the codimension t(r−1) is strictly between
zero and r^t−1. Apply the nonintegral configuration bound.
The exponent here falls short of the conjectured t−1/r^(t−1).
-/

noncomputable section
namespace Bounds1158
open Finset Filter Bounds1157
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n r s t u v : ℕ} {ε δ C : ℝ}


lemma gap (p : 2 ≤ t) (q : 2 ≤ r) : t*r+1 < r^t+t := by
  induction t, p using Nat.le_induction with
  | base => nlinarith
  | succ t b ih =>
    have i : 1 ≤ r^t := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ,Nat.succ_mul]
    nlinarith

lemma parameters (p : 2 ≤ t) (q : 2 ≤ r) :
    t < t*r ∧ 2 ≤ r^t ∧ ¬ (r^t-1) ∣ (t*r-t) := by
  have i := gap p q
  have k := Nat.mul_le_mul_left t q
  refine ⟨by omega,by omega,?_⟩
  intro w
  have := Nat.le_of_dvd (by omega : 0 < t*r-t) w
  omega

def exponent (t r : ℕ) : ℝ := (t:ℝ) - t * ((r:ℝ) - 1) / (↑(r^t : ℕ) - 1 : ℝ)

lemma rewrite_exponent (p : 2 ≤ t) (q : 2 ≤ r) :
    ((t:ℝ)*↑(r^t : ℕ) - ↑(t*r : ℕ)) / (↑(r^t : ℕ) - 1 : ℝ) = exponent t r := by
  obtain ⟨i,j,_⟩ := parameters p q
  rw [Sample.exponent i.le j,exponent,Nat.cast_sub i.le,Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ r^t),Nat.cast_one,mul_sub,mul_one]

theorem log_lower (p : 2 ≤ t) (q : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      C * (n:ℝ)^(exponent t r) * (Real.log n)^((↑(r^t : ℕ)-1 : ℝ)⁻¹) ≤
        (boxNumber n t r : ℝ) := by
  obtain ⟨i,j,h⟩ := parameters p q
  obtain ⟨C,a,b⟩ := Sample.nonintegral i j h
  rw [rewrite_exponent p q] at b
  refine ⟨C,a,?_⟩
  filter_upwards [b] with n l
  exact l.trans (Nat.cast_le.mpr (compare n t r))

theorem gain (p : 2 ≤ t) (q : 2 ≤ r) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^(exponent t r) < (boxNumber n t r : ℝ) := by
  obtain ⟨i,j,h⟩ := parameters p q
  have b := Sample.power_tail i j h C
  rw [rewrite_exponent p q] at b
  filter_upwards [b] with n l
  exact l.trans_le (Nat.cast_le.mpr (compare n t r))

#print axioms parameters
#print axioms log_lower
#print axioms gain
end Bounds1158
