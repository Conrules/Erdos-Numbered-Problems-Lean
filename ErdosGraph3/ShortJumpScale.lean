import ErdosGraph3.ShortJumpSeries
import ErdosGraph3.SixPrimeExists

/-!
# Field orders within a prescribed factor

For every integer m≥100 the interval (m,1.23m] contains a
prime. Apply this near a selected square or cube root of a
constant times the desired host order.
-/

noncomputable section
namespace Bounds766.Sampling
open scoped Classical

variable {k l n m p r a b : ℕ}

theorem prime_short (h : 100 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ m < p ∧ 100*p ≤ 123*m := by
  rcases lt_or_ge m 54563969 with j|j
  · exact through54563969 h j
  obtain ⟨p,hp,v,u⟩ := Interval.field_prime (m := m/540+1) (by omega)
  exact ⟨p,hp,by omega,by omega⟩

theorem prime_scale (hr : 0 < r) (hb : 0 < b) (h : b*100^r ≤ a*n) :
    ∃ p : ℕ, p.Prime ∧ 100 < p ∧ a*n < b*p^r ∧ b*(100*p)^r ≤ 123^r*(a*n) := by
  have ex : ∃ m : ℕ, a*n < b*(m+1)^r := by
    refine ⟨a*n,?_⟩
    exact lt_of_lt_of_le (Nat.lt_succ_self _)
      ((Nat.le_self_pow hr.ne' _).trans (Nat.le_mul_of_pos_left _ hb))
  let m := Nat.find ex
  have v : a*n < b*(m+1)^r := Nat.find_spec ex
  have g : 100 ≤ m := by
    by_contra! z
    exact v.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show m+1 ≤ 100 by omega) _)).trans h)
  have u : b*m^r ≤ a*n := by
    have w : ¬a*n < b*(m-1+1)^r := Nat.find_min ex (show m-1 < m by omega)
    rwa [Nat.sub_add_cancel (show 1 ≤ m by omega),not_lt] at w
  obtain ⟨p,hp,y,z⟩ := prime_short g
  refine ⟨p,hp,g.trans_lt y,v.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left y _)),?_⟩
  calc
    _ ≤ b*(123*m)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left z r)
    _ = 123^r * (b*m^r) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ u

theorem brown_order (h : 3000000 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 100 < p ∧ 9*n ≤ 20*p^3 ∧ 20*p^3 ≤ 17*n := by
  obtain ⟨p,v,q,r,s⟩ := prime_scale (n := n) (b := 20) (a := 9)
    (by decide : 0 < 3) (by decide) (by omega)
  rw [mul_pow] at s
  norm_num at s
  exact ⟨p,v,q,r.le,by omega⟩

theorem polarity_order (h : 30000 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 100 < p ∧ 9*n ≤ 20*p^2 ∧ 20*p^2 ≤ 14*n := by
  obtain ⟨p,v,q,r,s⟩ := prime_scale (n := n) (b := 20) (a := 9)
    (by decide : 0 < 2) (by decide) (by omega)
  rw [mul_pow] at s
  norm_num at s
  exact ⟨p,v,q,r.le,by omega⟩

#print axioms prime_short
#print axioms prime_scale
#print axioms brown_order
#print axioms polarity_order
end Bounds766.Sampling
