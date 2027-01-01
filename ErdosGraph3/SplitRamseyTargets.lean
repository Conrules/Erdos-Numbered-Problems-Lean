import ErdosGraph3.SplitRamseyBudget

/-!
# Explicit dyadic targets and cut parameter

For n = 2^(p+1), take t = n^(10(p+8)). This covers lists of size
n^p and the accumulation of errors down p cuts. Only the starting
level in the eventual bound depends on the fixed exponent C.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

variable {i j p n q t C : ℕ} {D H R : ℝ}

def target (p : ℕ) := 2^(p+1)

def time (n p : ℕ) := n^(10*(p+8))

lemma target_lt (p : ℕ) : p+1 < target p := Nat.lt_two_pow_self

lemma time_le (l : 2 ≤ n) : n ≤ time n p := by
  simpa [time] using Nat.pow_le_pow_right (show 0 < n by omega) (show 1 ≤ 10*(p+8) by omega)

lemma time_classes (l : 2 ≤ n) : (100*n*n^p)^10 ≤ time n p := by
  have b : 100 ≤ n^7 := le_trans (by decide : 100 ≤ 2^7) (Nat.pow_le_pow_left l 7)
  rw [time,mul_comm 10, pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_add,pow_succ _ 7,mul_comm (n^p)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b)

lemma time_slack (l : 2 ≤ n) : (n+1)^p ≤ time n p := by
  have j : n+1 ≤ n^2 := by nlinarith only [l]
  apply (Nat.pow_le_pow_left j p).trans
  rw [←pow_mul,time]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem ready (h : width C ≤ p) : Ready C p (target p) (time (target p) p) := by
  have a : 1 ≤ width C := by unfold width; omega
  have d := target_lt p
  have l : 3 ≤ target p := by omega
  have j := time_le (p := p) (show 2 ≤ target p by omega)
  have x := time_classes (p := p) (show 2 ≤ target p by omega)
  have f : 100 ≤ 100*target p*target p^p := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    omega
  have g := Nat.pow_le_pow_right (show 0 < 100*target p*target p^p by omega) (show 1 ≤ 10 by decide)
  rw [pow_one] at g
  have y := f.trans (g.trans x)
  exact ⟨rfl,l,y,j,by omega,by omega,x,time_slack (by omega)⟩

lemma Ready.large (u : Ready C p n t) : (n:ℝ) ≤ radius C (depth C n t p) p := by
  have a : 1 ≤ depth C n t p := by linarith only [u.big]
  have e : 1 ≤ p := by
    by_contra! z
    obtain rfl : p = 0 := by omega
    have := u.len
    have := u.npos
    norm_num at *
    omega
  have b : 1 ≤ width C := by unfold width; omega
  have l := ((Nat.cast_le (α := ℝ)).mpr u.larger).trans u.tBound
  have j := pow_le_pow_right₀ a b
  rw [pow_one] at j
  have y := pow_le_pow_right₀ (one_le_pow₀ (n := width C) a) e
  rw [pow_one] at y
  exact l.trans (j.trans y)

#print axioms time_classes
#print axioms time_slack
#print axioms ready
#print axioms Ready.large
end Bounds562.Split
