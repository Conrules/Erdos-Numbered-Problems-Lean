import ErdosGraph3.RareDual

/-!
# Setting the two degree parameters

A direct greedy estimate disposes of small orders. Above that cutoff
one may raise the smaller degree parameter to the first integer no less
than r⁵⁰ without spending the spare power of r in the mixed inequality.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {X r p q β u γ : ℝ} {d e z : ℕ}

lemma dual_base (one : 1 ≤ X)
    (cap : (2:ℝ)^100*(d:ℝ)^5 ≤ X^2*(log X)^5)
    (hard : ¬ 2916*(d:ℝ)^5 ≤ X^2) :
    ∃ r : ℝ, X = r^128 ∧ 2^40 ≤ r ∧ 1024 ≤ log r ∧ r^50 ≤ (d:ℝ) ∧
      (2:ℝ)^65*(d:ℝ)^5 ≤ X^2*(log r)^5 := by
  obtain ⟨r,rr,size⟩ := reserve_root one (by decide : 32 ≤ 128)
  have xp := one_pos.trans_le one
  have rp := one_pos.trans_le rr
  have top : (2:ℝ)^65*(d:ℝ)^5 ≤ X^2*(log r)^5 := by
    rw [show log X = 128*log r by rw [size,log_pow]; norm_num] at cap
    linarith only [cap]
  have logbig : 1024 ≤ log r := by
    by_contra! e
    have a := pow_le_pow_left₀ (log_nonneg rr) e.le 5
    linarith only [hard,top,mul_le_mul_of_nonneg_left a (sq_nonneg X),sq_nonneg X]
  have huge : 2^40 ≤ r := by
    rw [← log_le_log_iff (by norm_num) rp,log_pow]
    norm_num
    linarith only [log_two,logbig]
  refine ⟨r,size,huge,logbig,?_,top⟩
  have a : 2916 ≤ r^6 := by linarith only [huge,le_self_pow₀ rr (by decide : 6 ≠ 0)]
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (Nat.cast_nonneg d)
  rw [size] at hard
  linarith only [mul_le_mul_of_nonneg_right a (pow_pos rp 250).le,hard]

lemma padded_cost (size : X = r^128) (huge : 2^40 ≤ r) (logbig : 1024 ≤ log r)
    (top : (2:ℝ)^65*(d:ℝ)^5 ≤ X^2*(log r)^5) (l : (e:ℝ) ≤ 2*r^50) :
    (2:ℝ)^163*(d:ℝ)^10*(e:ℝ)^5 ≤ X^6*(log r)^11 := by
  have rr : 1 ≤ r := by linarith
  have lp : 0 < log r := by linarith
  have a : (2:ℝ)^38 * r^250 ≤ X^2 * log r := by
    rw [size]
    have b : (2:ℝ)^38 ≤ r^6 := by linarith only [huge,le_self_pow₀ rr (by decide : 6 ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_right b (pow_nonneg (zero_le_one.trans rr) 250),
      mul_le_mul_of_nonneg_left logbig (sq_nonneg (r^128)),sq_nonneg (r^128)]
  have dn := Nat.cast_nonneg (α := ℝ) d
  have pn : (0:ℝ) ≤ 2 := by norm_num
  calc
    _ ≤ (2:ℝ)^163*(d:ℝ)^10*(2*r^50)^5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg e) l 5)
        (mul_nonneg (pow_nonneg pn 163) (pow_nonneg dn 10))
    _ = (2^65*(d:ℝ)^5)^2 * (2^38*r^250) := by ring
    _ ≤ (X^2*(log r)^5)^2 * (X^2 * log r) := mul_le_mul
      (pow_le_pow_left₀ (mul_nonneg (pow_nonneg pn 65) (pow_nonneg dn 5)) top 2) a
      (mul_nonneg (pow_nonneg pn 38) (pow_nonneg (zero_le_one.trans rr) 250)) (sq_nonneg _)
    _ = _ := by ring

#print axioms dual_base
#print axioms padded_cost
end Bounds567.Packing.Rare
