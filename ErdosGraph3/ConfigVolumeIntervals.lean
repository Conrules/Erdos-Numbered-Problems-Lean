import ErdosGraph3.ConfigVolumeThreshold

/-!
# Closed intervals for the dense threshold

Each step from ra+k to ra+k+1 multiplies the product by
(a+1)/a for a positive. For instance, crossing 2^k while
staying at most 2^(k+1) gives threshold r+k+1 when k<r.
-/

noncomputable section
namespace Bounds1157.Volume
open Finset Filter Bounds1158 Bounds1157.Sample
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {ι : Fin r × Fin q ↪ V} {D : Fin r → Finset (Fin q)} {U : Finset V}

open scoped ENat

lemma quotient_remainder (p : 0 < r) (i : k ≤ r) (a : ℕ) :
    volume r (r*a+k) = a^(r-k)*(a+1)^k := by
  rcases i.eq_or_lt with h|h
  · subst k
    rw [← Nat.mul_succ,multiple p,Nat.sub_self,pow_zero,one_mul]
  have f : (r*a+k)/r = a := by
    rw [add_comm,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt h,zero_add]
  have g : (r*a+k)%r = k := by
    rw [add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  rw [volume,f,g]

theorem general_interval (p : 2 ≤ r) (i : k < r) (z : a^(r-k)*(a+1)^k < s)
    (w : s ≤ a^(r-(k+1))*(a+1)^(k+1)) :
    threshold r r s = (↑(r*a+k+1 : ℕ) : ℕ∞) := by
  apply bracket p
  · rwa [quotient_remainder (by omega) i.le]
  · rwa [add_assoc,quotient_remainder (by omega) i]

theorem powers_of_two (p : 2 ≤ r) (i : k < r) (a : 2^k < s) (b : s ≤ 2^(k+1)) :
    threshold r r s = (↑(r+k+1 : ℕ) : ℕ∞) := by
  simpa using general_interval (a := 1) (s := s) p i (by simpa using a) (by simpa using b)

theorem powers (p : 2 ≤ r) (i : 0 < a)
    (z : (a-1)*a^(r-1) < s) (w : s ≤ a^r) :
    threshold r r s = (↑(r*a : ℕ) : ℕ∞) := by
  have h : r*(a-1)+(r-1)+1 = r*a := by
    rw [add_assoc,Nat.sub_add_cancel (by omega),← Nat.mul_succ,Nat.succ_eq_add_one,
      Nat.sub_add_cancel i]
  rw [← h]
  apply general_interval p (by omega)
  · rwa [Nat.sub_sub_self (by omega : 1 ≤ r),pow_one,Nat.sub_add_cancel i]
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ r),Nat.sub_self,pow_zero,
      one_mul,Nat.sub_add_cancel i]

#print axioms quotient_remainder
#print axioms general_interval
#print axioms powers_of_two
#print axioms powers
end Bounds1157.Volume
