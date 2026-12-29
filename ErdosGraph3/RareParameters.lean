import ErdosGraph3.RareBalance

/-!
# No unspecified lower cutoff

The hypothesis 2^240 d^15 ≤ X^6 (log X)^11 either gives the old greedy
criterion or fixes all the parameters of Phase.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {X r p q n D β : ℝ} {d t : ℕ}

lemma find_phase (one : 1 ≤ X)
    (lim : (2:ℝ)^240*(d:ℝ)^15 ≤ X^6*(log X)^11) :
    2916*(d:ℝ)^5 ≤ X^2 ∨ ∃ r q β, Phase X r q β d ∧ SparseCost X q β d := by
  obtain ⟨r,rr,size⟩ := reserve_root one (by decide : 32 ≤ 128)
  have xp := one_pos.trans_le one
  have rp := one_pos.trans_le rr
  have top : (2:ℝ)^163*(d:ℝ)^15 ≤ X^6*(log r)^11 := by
    rw [show log X = 128*log r by rw [size,log_pow]; norm_num] at lim
    linarith only [lim]
  by_cases easy : 2916*(d:ℝ)^5 ≤ X^2
  · exact Or.inl easy
  have logbig : 1024 ≤ log r := by
    by_contra! e
    have a := pow_le_pow_left₀ (log_nonneg rr) e.le 11
    have b := pow_le_pow_left₀ (sq_nonneg X) (le_of_not_ge easy) 3
    linarith only [b,top,mul_le_mul_of_nonneg_left a (pow_pos xp 6).le,pow_pos xp 6]
  have huge : 2^40 ≤ r := by
    rw [← log_le_log_iff (by norm_num) rp,log_pow]
    norm_num
    linarith only [log_two,logbig]
  have dn := Nat.cast_nonneg (α := ℝ) d
  have lo : r^50 ≤ (d:ℝ) := by
    have a : 2916 ≤ r^6 := by linarith only [huge,le_self_pow₀ rr (by decide : 6 ≠ 0)]
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) dn
    rw [size] at easy
    linarith only [mul_le_mul_of_nonneg_right a (pow_pos rp 250).le,easy]
  have hi : (d:ℝ) ≤ r^53 := by
    apply le_of_pow_le_pow_left₀ (by decide : (15:ℕ) ≠ 0) (pow_pos rp 53).le
    have u := pow_le_pow_left₀ (log_nonneg rr) (show log r ≤ r by
      linarith [log_le_sub_one_of_pos rp]) 11
    rw [size] at top
    linarith only [top,mul_le_mul_of_nonneg_left u (pow_pos rp 768).le,
      pow_le_pow_right₀ rr (by decide : 779 ≤ 795),pow_nonneg dn 15]
  let q := 8192*(d:ℝ)/log r
  have lp : 0 < log r := by linarith
  have dp := (pow_pos rp 50).trans_le lo
  have qp : 0 < q := by unfold q; positivity
  have price : 8192*(d:ℝ) = q*log r := (div_mul_cancel₀ _ lp.ne').symm
  let β := √(q^5)
  have bp : 0 < β := sqrt_pos_of_pos (pow_pos qp 5)
  have sq : q^5 = β^2 := (sq_sqrt (pow_pos qp 5).le).symm
  obtain ⟨short,rare⟩ := price_balance xp logbig top qp price bp sq
  refine Or.inr ⟨r,q,β,⟨size,huge,lo,hi,price,?_,?_,bp,sq,short⟩,rare⟩
  · apply le_of_mul_le_mul_right _ lp
    linarith only [price,lo,dp,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos rp)
      (pow_pos rp 49).le,pow_pos rp 49]
  linarith only [price,hi,mul_le_mul_of_nonneg_right logbig qp.le,
    mul_le_mul_of_nonneg_right huge (pow_pos rp 53).le,pow_pos rp 53]

#print axioms find_phase
end Bounds567.Packing.Rare
