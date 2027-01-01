import ErdosGraph3.SquareThinTransfer

/-!
# The logarithmic factor in the comparison

With b close to log₂ n the refined comparison has a loss of
order log n / log log n. The weaker version with an explicit
constant suffices for comparing the growth exponents.
-/

noncomputable section
namespace Bounds667.Square
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds552 (Thin thin_of_no_cycle)
open Bounds544.Shearer (deg)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w u : V} {n N m k p q r t a b d i j : ℕ}

theorem improved (e : n < R4 (k+1)) (a : 1 ≤ b) (l : n ≤ 2^b) :
    H 4 3 n * log (((b:ℝ)+1)/2) ≤ (2*(b:ℝ)-2)*k := by
  have j : 2 ≤ 2*b := by omega
  have v := Bounds159.Weight.shifted j
  have u := mul_le_mul_of_nonneg_left (ramsey_transfer e a l)
    (Bounds159.Weight.excess_nonneg 2 (2*b))
  rw [Bounds159.Weight.excess_eq j] at u v
  push_cast at u v
  rw [show (2*(b:ℝ)+2)/(2+2) = (b+1)/2 by ring] at v
  linarith only [u,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) (H 4 3 n))]

def penalty : ℝ := 2 / log 2 + 3

lemma log_two : 0 < log 2 := log_pos (by norm_num)
lemma penalty_pos : 0 < penalty := by have := log_two;unfold penalty;positivity

lemma bits (a : 1 ≤ n) (l : 1 ≤ log n) :
    ∃ b : ℕ, 1 ≤ b ∧ n ≤ 2^b ∧ (↑(2*b+1:ℕ):ℝ) ≤ penalty * log n := by
  have j : (0:ℝ) < n := by exact_mod_cast a
  have p := zero_lt_one.trans_le l
  let b := ⌈log n / log 2⌉₊
  have h := log_two
  have t : log n ≤ b*log 2 := (div_le_iff₀ h).mp (Nat.le_ceil _)
  refine ⟨b,?_,?_,?_⟩
  · by_contra! e
    rw [show b = 0 by omega,Nat.cast_zero,zero_mul] at t
    exact p.not_ge t
  · have w : (n:ℝ) ≤ 2^b := (log_le_log_iff j (by positivity)).mp (by rw [log_pow];exact t)
    exact_mod_cast w
  have v : (b:ℝ) < log n/log 2+1 := Nat.ceil_lt_add_one (by positivity)
  push_cast
  rw [penalty,div_eq_mul_inv]
  rw [div_eq_mul_inv] at v
  linarith only [v,l]

theorem estimate (e : n < R4 (k+1)) (a : 1 ≤ n) (l : 1 ≤ log n) :
    (H 4 3 n:ℝ) ≤ penalty * log n * k := by
  obtain ⟨b,j,u,v⟩ := bits a l
  refine le_trans ?_ (mul_le_mul_of_nonneg_right v (Nat.cast_nonneg k))
  exact_mod_cast binary e j u
#print axioms improved
#print axioms bits
#print axioms estimate
end Bounds667.Square
