import ErdosGraph3.RareLinear

/-!
# Two degree parameters for the H₅ packing argument

The outer price q pays for the degeneracy d of the full target.
The inner price u pays for the degeneracy e of a small part only.
At the threshold γ² = u⁵ the sparse case costs d⁴ q⁶ u⁵ up to
constants. In terms of degeneracies this gives d¹⁰ e⁵.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {X r p q β u γ : ℝ} {d e z : ℕ}

lemma mixed_cost (h : Phase X r q β d) (k : Phase X r u γ e)
    (lim : (2:ℝ)^163*(d:ℝ)^10*(e:ℝ)^5 ≤ X^6*(log r)^11) :
    SparseCost X q γ d := by
  have a : 1024^2*(d:ℝ)^4*q^6*u^5 ≤ X^6 := by
    apply le_of_mul_le_mul_right _ (pow_pos h.lp 11)
    calc
      _ = 1024^2*(d:ℝ)^4*(q*log r)^6*(u*log r)^5 := by ring
      _ = (2:ℝ)^163*(d:ℝ)^10*(e:ℝ)^5 := by rw [← h.price,← k.price]; ring
      _ ≤ _ := lim
  unfold SparseCost
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (pow_pos h.xp 3).le
  calc
    _ = 1024^2*(d:ℝ)^4*q^6*γ^2 := by ring
    _ = 1024^2*(d:ℝ)^4*q^6*u^5 := by rw [k.square]
    _ ≤ _ := by linarith only [a]

lemma make_phase (size : X = r^128) (huge : 2^40 ≤ r) (logbig : 1024 ≤ log r)
    (lo : r^50 ≤ (d:ℝ)) (top : (2:ℝ)^65*(d:ℝ)^5 ≤ X^2*(log r)^5) :
    ∃ q β, Phase X r q β d := by
  have rr : 1 ≤ r := by linarith
  have rp := one_pos.trans_le rr
  have xp : 0 < X := by rw [size]; positivity
  have hi : (d:ℝ) ≤ r^53 := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (pow_pos rp 53).le
    have v := pow_le_pow_left₀ (log_nonneg rr) (show log r ≤ r by
      linarith [log_le_sub_one_of_pos rp]) 5
    rw [size] at top
    linarith only [top,mul_le_mul_of_nonneg_left v (pow_pos rp 256).le,
      pow_le_pow_right₀ rr (by decide : 261 ≤ 265),pow_pos rp 261]
  let q := 8192*(d:ℝ)/log r
  have lp : 0 < log r := by linarith
  have dp := (pow_pos rp 50).trans_le lo
  have qp : 0 < q := by unfold q; positivity
  have price : 8192*(d:ℝ) = q*log r := (div_mul_cancel₀ _ lp.ne').symm
  let β := √(q^5)
  have bp : 0 < β := sqrt_pos_of_pos (pow_pos qp 5)
  have sq : q^5 = β^2 := (sq_sqrt (pow_pos qp 5).le).symm
  have short : β ≤ X := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) xp.le
    rw [← sq]
    apply le_of_mul_le_mul_right _ (pow_pos lp 5)
    rw [← mul_pow,← price,mul_pow]
    linarith only [top]
  refine ⟨q,β,size,huge,lo,hi,price,?_,?_,bp,sq,short⟩
  · apply le_of_mul_le_mul_right _ lp
    linarith only [price,lo,dp,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos rp)
      (pow_pos rp 49).le,pow_pos rp 49]
  linarith only [price,hi,mul_le_mul_of_nonneg_right logbig qp.le,
    mul_le_mul_of_nonneg_right huge (pow_pos rp 53).le,pow_pos rp 53]

#print axioms mixed_cost
#print axioms make_phase
end Bounds567.Packing.Rare
