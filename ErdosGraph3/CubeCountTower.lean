import ErdosGraph3.CubeCountQueries
import Mathlib.Data.Nat.Log

/-!
# Bounding the dimension threshold for exact count queries

We bound the displayed finite Ramsey expression by a tower of
three exponentials whose top argument grows linearly in the
query budget. All arithmetic in this file is over the naturals.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Palette

def tower (x : ℕ) := 2^(2^(2^x))

def scale (N m : ℕ) := Nat.log 2 (N+m+1) + 1

def shift (N : ℕ) := scale N (Window.depthLimit N) + 5

theorem two_growth (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem colors_le (r : ℕ) : 2^(3*r) + 2 ≤ 2^(3*r+2) := by
  have t : 0 < 2^(3*r) := by positivity
  rw [pow_add]
  omega

theorem exp_bound (r m N : ℕ) :
    (3*r+2) * (2^(3*r)*m+1) ≤ 2^(4*r+scale N m+2) := by
  have a : 3*r+2 ≤ 4*2^r := by have := two_growth r; omega
  have b : m+1 ≤ 2^scale N m := by
    have t := Nat.lt_pow_succ_log_self (b := 2) (by decide) (N+m+1)
    unfold scale
    omega
  have w : 2^(3*r)*m+1 ≤ 2^(3*r)*2^scale N m := by
    apply le_trans _ (Nat.mul_le_mul_left _ b)
    rw [mul_add,mul_one]
    exact Nat.add_le_add_left (one_le_pow₀ (by decide)) _
  refine (Nat.mul_le_mul a w).trans_eq ?_
  rw [show (4 : ℕ) = 2^2 by decide,← pow_add,← pow_add,← pow_add]
  congr 1
  omega

theorem top_bound (r m N : ℕ) :
    Triples.length (2^(3*r)) m ≤ 2^(2^(4*r+scale N m+2)) := by
  refine (Nat.pow_le_pow_left (colors_le r) _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (exp_bound r m N)

theorem reservoir_bound {q s N D : ℕ} (dp : 0 < D) (hn : 2*N ≤ 2^D)
    (hq : q ≤ 2^D) (hs : s ≤ 2^D) :
    2*N * (q^s+1)^s ≤ 2^(2^(8*D)) := by
  have a : q^s+1 ≤ 2^(D*s+1) := by
    rw [pow_succ,pow_mul]
    have u := Nat.pow_le_pow_left hq s
    have t : 0 < (2^D)^s := by positivity
    omega
  refine (Nat.mul_le_mul hn (Nat.pow_le_pow_left a s)).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have b : D ≤ 2^D := (Nat.le_succ _).trans (two_growth D)
  have e : D + (D*s+1)*s ≤ 2^D + (2^D * 2^D + 1) * 2^D :=
    Nat.add_le_add b (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul b hs) 1) hs)
  refine e.trans ?_
  have t : (2 : ℕ)^D ≤ (2^D)^3 := Nat.le_self_pow (by decide) _
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : D*3+2 ≤ 8*D)
  rw [pow_add,pow_mul] at h
  linarith only [h,t,Nat.zero_le (2^D)]

theorem size_tower (N r : ℕ) : size N r ≤ tower (4*r + shift N) := by
  let m := Window.depthLimit N
  let D := 2^(4*r+scale N m+2)
  have d : 0 < D := by unfold D; positivity
  have t : N+1 ≤ 2^scale N m := by
    have a := Nat.lt_pow_succ_log_self (b := 2) (by decide) (N+m+1)
    unfold scale
    omega
  have a : 2*N ≤ 2^D := by
    have e : 2*N ≤ D := by
      have v := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show scale N m+1 ≤ 4*r+scale N m+2 by omega)
      rw [pow_succ] at v
      unfold D
      omega
    exact e.trans ((Nat.le_succ _).trans (two_growth D))
  have b : 2^(3*r) ≤ 2^D := Nat.pow_le_pow_right (by decide)
    (le_trans (by omega : 3*r ≤ (4*r+scale N m+2)+1) (two_growth _))
  have v := reservoir_bound d a b (top_bound r m N)
  rw [size,bound,← mul_assoc,mul_comm N 2,
    show 2^r*(2^r*2^r) = 2^(3*r) by rw [mul_comm 3 r,pow_mul]; ring]
  have e : 8*D = 2^(4*r+shift N) := by
    change 2^3 * 2^(4*r+scale N m+2) = 2^(4*r+(scale N m+5))
    rw [← pow_add]
    congr 1
    omega
  rw [e] at v
  exact v

end Palette

#print axioms Palette.top_bound
#print axioms Palette.size_tower
end Bounds86
