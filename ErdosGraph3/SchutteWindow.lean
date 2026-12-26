import ErdosGraph3.SchutteMode
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# A square-root loss in the binomial estimate

For a binomial variable with integer mean n, the expected absolute
deviation from n equals 2 n (1 - n/m) times the mass at n. A triangular
window of radius r then gives a mode estimate with loss (2n + r²)/r.
This avoids using Stirling's formula and all rounding of square roots.
-/

namespace Bounds902.Sample
open Finset

private def flux (m n i : ℕ) := i*(m-n)*term m n i
private def dev (m n i : ℕ) := Nat.dist i n * term m n i

variable {m n i : ℕ}

private theorem flux_next (hi : i ≤ m) :
    flux m n (i+1) = n*(m-i)*term m n i := by
  rcases hi.eq_or_lt with rfl | lt
  · simp [flux,term]
  · exact step_eq lt

private theorem flux_left (hn : n < m) (hi : i ≤ n) :
    m * ∑ j ∈ range i, dev m n j = flux m n i := by
  induction i with
  | zero => simp [flux]
  | succ i ih =>
    rw [sum_range_succ, Nat.mul_add, ih (by omega), flux_next (by omega)]
    unfold flux dev
    rw [Nat.dist_eq_sub_of_le (by omega : i ≤ n), ← Nat.mul_assoc m,
        ← Nat.add_mul]
    congr 1
    have eq : i*(m-n) + m*(n-i) + (i*n+m*i) = n*(m-i) + (i*n+m*i) := by
      have a := Nat.sub_add_cancel hn.le
      have b := Nat.sub_add_cancel (show i ≤ n by omega)
      have c := Nat.sub_add_cancel (show i ≤ m by omega)
      nlinarith
    omega

private theorem flux_right (hn : n < m) (k : ℕ) (hk : n+k ≤ m+1) :
    m * ∑ j ∈ range k, dev m n (n+j) + flux m n (n+k) = flux m n n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.mul_add,add_assoc, ← add_assoc n k 1,
      flux_next (by omega)]
    rw [← ih (by omega)]
    congr 1
    unfold flux dev
    rw [Nat.dist_eq_sub_of_le_right (by omega : n ≤ n+k),Nat.add_sub_cancel_left,
      ← Nat.mul_assoc m, ← Nat.add_mul]
    congr 1
    have a := Nat.sub_add_cancel hn.le
    have b := Nat.sub_add_cancel (show n+k ≤ m by omega)
    nlinarith

theorem absolute_deviation (hn : n < m) :
    m * ∑ i ∈ range (m+1), Nat.dist i n * term m n i =
      2 * n * (m-n) * term m n n := by
  let k := m+1-n
  have e : n+k = m+1 := by unfold k; omega
  have r := flux_right hn k e.le
  rw [e, show flux m n (m+1) = 0 by simp [flux,term],Nat.add_zero] at r
  change m * ∑ i ∈ range (m+1), dev m n i = _
  rw [← e,sum_range_add,Nat.mul_add,flux_left hn le_rfl,r]
  unfold flux
  ring

theorem triangle_window (m n r : ℕ) :
    ∑ i ∈ range (m+1), (r-Nat.dist i n) ≤ r^2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have add : ∀ i, r+1-Nat.dist i n =
        (r-Nat.dist i n) + if Nat.dist i n ≤ r then 1 else 0 := by
      intro i
      split <;> omega
    have sub : (range (m+1)).filter (fun i => Nat.dist i n ≤ r) ⊆ Icc (n-r) (n+r) := by
      intro i h
      have d := (mem_filter.mp h).2
      rw [mem_Icc]
      unfold Nat.dist at d
      omega
    simp_rw [add]
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,Nat.mul_one,Nat.cast_id]
    have card := card_le_card sub
    rw [Nat.card_Icc] at card
    rw [show (r+1)^2 = r^2+2*r+1 by ring]
    omega

theorem modal_window (hn : n < m) (r : ℕ) :
    r*m^m ≤ (2*n + r^2)*(n^n*(m-n)^(m-n)*m.choose n) := by
  have sum : m^m = ∑ i ∈ range (m+1), term m n i := by
    simpa [term,Nat.add_sub_of_le hn.le] using add_pow n (m-n) m
  have small : ∑ i ∈ range (m+1), Nat.dist i n * term m n i ≤ 2*n*term m n n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
    rw [absolute_deviation hn]
    calc
      _ ≤ 2*n*m*term m n n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = _ := by ring
  rw [sum,mul_sum]
  change _ ≤ (2*n+r^2)*term m n n
  calc
    _ ≤ ∑ i ∈ range (m+1), (Nat.dist i n * term m n i + (r-Nat.dist i n)*term m n n) := by
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ (Nat.dist i n+(r-Nat.dist i n))*term m n i :=
          Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by
          rw [Nat.add_mul]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _
            (mode hn i (Nat.le_of_lt_succ (mem_range.mp hi)))) _
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,Nat.add_mul]
      exact Nat.add_le_add small (Nat.mul_le_mul_right _ (triangle_window m n r))

#print axioms modal_window
end Bounds902.Sample
