import ErdosGraph3.BipartiteEmbedding

/-!
# A sufficient field size for an arbitrary symmetric pattern

The recurrence in BipartiteEmbedding gives a convenient finite
test. For positive order r, the closed condition q ≥ 9·4^(r−1)
implies that test. This uses 2√(nq) ≤ (n+1)√q.
-/

namespace Bounds558.Signs

theorem bias_allowance (q n : ℕ) :
    2*Nat.sqrt (n*q) ≤ (n+1)*(Nat.sqrt q+1) := by
  have h := Nat.sqrt_le' (n*q)
  have f : q < (Nat.sqrt q+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have u : 4*n ≤ (n+1)^2 := by nlinarith [sq_nonneg ((n:ℤ)-1)]
  have z := Nat.mul_le_mul_right q u
  have a := Nat.mul_le_mul_left ((n+1)^2) f.le
  by_contra! e
  nlinarith only [h,z,a,Nat.pow_lt_pow_left e (by decide : 2 ≠ 0)]

theorem reserve_estimate (q n : ℕ) :
    2*reserve q (n+1)+(n+3)*(Nat.sqrt q+1)+2 ≤
      2^n*(3*(Nat.sqrt q+1)+4) := by
  induction n with
  | zero => simp [reserve]; omega
  | succ n ih =>
    rw [reserve_succ q (n+1),pow_succ]
    linarith only [ih,bias_allowance q (n+1)]

theorem sufficient {q r : ℕ} (h : 9*4^(r-1) ≤ q) :
    2*reserve q r+1 ≤ q := by
  cases r with
  | zero =>
    simp [reserve] at h ⊢
    omega
  | succ n =>
    have s : 3*2^n ≤ Nat.sqrt q := by
      apply Nat.le_sqrt'.mpr
      rw [mul_pow,← pow_mul,mul_comm n, pow_mul]
      exact h
    have a := Nat.mul_le_mul_right (Nat.sqrt q) s
    have b := Nat.sqrt_le' q
    have c := reserve_estimate q n
    linarith only [a,b,c,s,Nat.zero_le (n*Nat.sqrt q),Nat.zero_le n,Nat.zero_le (2^n)]

variable {I K : Type} [Fintype I] [Field K] [Fintype K] [DecidableEq K]
  {S : I → I → ℤ}

theorem Pattern.effective (p : Pattern S) (odd : ringChar K ≠ 2)
    (enough : 2*reserve (Fintype.card K) (Fintype.card I)+1 ≤ Fintype.card K) :
    Design K (Fintype.card I) := by
  obtain ⟨a,h⟩ := p.realize odd enough
  exact p.design odd h

theorem Pattern.large (p : Pattern S) (odd : ringChar K ≠ 2)
    (big : 9*4^(Fintype.card I-1) ≤ Fintype.card K) :
    Design K (Fintype.card I) := p.effective odd (sufficient big)

#print axioms sufficient
#print axioms Pattern.large
end Bounds558.Signs
