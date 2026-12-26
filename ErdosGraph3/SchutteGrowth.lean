import ErdosGraph3.SchutteProduct

/-!
# Effective control of geometric growth

All parameters are integers. A multiplicative surplus of at least
1/c on each block suffices at an explicit threshold. The final incomplete
block is handled one factor at a time.
-/

namespace Bounds902.Product

private theorem bernoulli {a b c : ℕ} (hc : 0 < c) (g : (c+1)*b ≤ c*a)
    (i : ℕ) : (c+i)*b^i ≤ c*a^i := by
  have base : b ≤ a := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right b (Nat.le_succ c)).trans g) hc
  induction i with
  | zero => simp
  | succ i ih =>
    have line : (c+(i+1))*b ≤ (c+i)*a := by
      rw [show c+(i+1) = (c+1)+i by omega, Nat.add_mul (c+1),Nat.add_mul c i]
      exact Nat.add_le_add g (Nat.mul_le_mul_left i base)
    calc
      _ = (c+(i+1))*b*b^i := by ring
      _ ≤ (c+i)*a*b^i := Nat.mul_le_mul_right _ line
      _ = ((c+i)*b^i)*a := by ring
      _ ≤ (c*a^i)*a := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

theorem chunks {a b c : ℕ} (hc : 0 < c) (g : (c+1)*b ≤ c*a) (t : ℕ) :
    2^(t/c) * b^t ≤ a^t := by
  have base : b ≤ a := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right b (Nat.le_succ c)).trans g) hc
  have grow : 2*b^c ≤ a^c := by
    apply Nat.le_of_mul_le_mul_left _ hc
    rw [← Nat.mul_assoc, Nat.mul_two]
    exact bernoulli hc g c
  have whole : 2^(t/c)*b^(c*(t/c)) ≤ a^(c*(t/c)) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left grow _
  have remle : b^(t%c) ≤ a^(t%c) := Nat.pow_le_pow_left base _
  calc
    _ = (2^(t/c)*b^(c*(t/c)))*b^(t%c) := by
      rw [Nat.mul_assoc, ← pow_add, Nat.div_add_mod]
    _ ≤ a^(c*(t/c))*a^(t%c) := Nat.mul_le_mul whole remle
    _ = _ := by rw [← pow_add,Nat.div_add_mod]

/-- The factor 2 in the exponent lets one half dominate the number of
chunks and the other half dominate a fixed multiplier. -/
theorem surplus {n M t a b c q : ℕ} (hc : 0 < c) (hb : 0 < b)
    (g : (c+1)*b ≤ c*a) (cut : 2*M*c ≤ 2^q)
    (large : q*c ≤ t) (small : n < 2*M*(t+1)) :
    n*b^(2*t) < a^(2*t) := by
  have hq : q ≤ t/c := (Nat.le_div_iff_mul_le hc).mpr large
  have lo := cut.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hq)
  have hi : t+1 ≤ (t/c+1)*c := by
    have lt := Nat.mod_lt t hc
    rw [Nat.succ_mul,Nat.mul_comm (t/c) c]
    have h := Nat.div_add_mod t c
    omega
  have expo : n < 2^(t/c)*2^(t/c) := by
    calc
      _ < 2*M*(t+1) := small
      _ ≤ 2*M*((t/c+1)*c) := Nat.mul_le_mul_left _ hi
      _ = (2*M*c)*(t/c+1) := by ring
      _ ≤ _ := Nat.mul_le_mul lo (Nat.lt_two_pow_self)
  have part := chunks hc g t
  calc
    _ < (2^(t/c)*2^(t/c))*b^(2*t) :=
      Nat.mul_lt_mul_of_pos_right expo (Nat.pow_pos hb)
    _ = (2^(t/c)*b^t)*(2^(t/c)*b^t) := by rw [two_mul t,pow_add]; ring
    _ ≤ a^t*a^t := Nat.mul_le_mul part part
    _ = _ := by rw [two_mul t,pow_add]

/-- On the final incomplete block each ratio is at least two. -/
theorem tail {v h r : ℕ} (len : r ≤ v) (short : v ≤ h) :
    2^r * v.descFactorial r ≤ (v+h).descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have point : 2*(v-r) ≤ v+h-r := by omega
    rw [pow_succ',Nat.descFactorial_succ,Nat.descFactorial_succ,
        mul_mul_mul_comm 2]
    exact Nat.mul_le_mul point (ih (by omega))

theorem with_tail {n M t v h A B : ℕ} (len : M*(2*t) ≤ n) (hn : n ≤ v)
    (short : v ≤ h+M*(2*t))
    (pre : A^(2*t)*v.descFactorial (M*(2*t)) ≤
      B^(2*t)*(v+h).descFactorial (M*(2*t))) :
    (2^(n-M*(2*t))*A^(2*t))*v.descFactorial n ≤ B^(2*t)*(v+h).descFactorial n := by
  let k := M*(2*t)
  have fk : k ≤ n := len
  have e := tail (v := v-k) (r := n-k) (h := h) (by omega) (by unfold k; omega)
  have both := Nat.mul_le_mul e pre
  change _ * (A^(2*t)*v.descFactorial k) ≤ _ * (B^(2*t)*(v+h).descFactorial k) at both
  rw [mul_mul_mul_comm (2^(n-k)), Nat.descFactorial_mul_descFactorial (n := v) fk] at both
  conv_rhs at both =>
    rw [mul_left_comm,show v-k+h = v+h-k by omega,
      Nat.descFactorial_mul_descFactorial fk]
  exact both

end Bounds902.Product
