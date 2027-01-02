import ErdosGraph3.StarPlaneUpper

/-!
# Explicit transfer of a prime-power gap to a Ramsey error

We pay at most the distance to an available prime power above
√n. The exact formula retains a nonnegative quadratic correction.
The proof is deterministic throughout.
-/

noncomputable section
namespace Bounds552.Plane
open Finset SimpleGraph
open scoped Classical

open Real Filter
open scoped Topology
variable {n N q m k d r : ℕ} {x y c ε : ℝ}

lemma cast_pos (h : IsPrimePow q) : 0 < (q:ℝ) := by
  exact Nat.cast_pos.mpr (by have := h.two_le; omega)

lemma quotient (n : ℕ) (h : IsPrimePow q) :
    (n:ℝ)/q < ((↑(n/q:ℕ):ℝ) + 1) := by
  rw [div_lt_iff₀ (cast_pos h)]
  have t := Nat.mod_lt n (show 0 < q by have := h.two_le; omega)
  have u := Nat.mod_add_div n q
  have v : n < (n/q+1)*q := by rw [add_mul,one_mul,mul_comm];omega
  exact_mod_cast v

theorem lower_real (h : IsPrimePow q) (a : n ≤ q^2) :
    (n:ℝ) + (n:ℝ)/q < ramsey n := by
  calc
    _ < (n:ℝ) + (↑(n/q:ℕ)+1) := by linarith only [quotient n h]
    _ ≤ ramsey n := by
      rw [← add_assoc]
      exact_mod_cast prime_power h a

lemma loss_identity (h : IsPrimePow q) (n : ℕ) :
    (n:ℝ)/q = √(n:ℝ) - (q-√(n:ℝ)) + ((q:ℝ)-√(n:ℝ))^2/q := by
  have u := cast_pos h
  field_simp
  nlinarith only [sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]

theorem prime_error (h : IsPrimePow q) (a : √(n:ℝ) ≤ q) :
    (n:ℝ) + √(n:ℝ) - (q-√(n:ℝ)) < ramsey n := by
  have b : n ≤ q^2 := by
    have v := pow_le_pow_left₀ (sqrt_nonneg _) a 2
    rw [sq_sqrt (Nat.cast_nonneg _)] at v
    exact_mod_cast v
  have i := lower_real h b
  rw [loss_identity h n] at i
  linarith only [i,div_nonneg (sq_nonneg ((q:ℝ)-√(n:ℝ))) (cast_pos h).le]

theorem upper_real (i : 2 ≤ n) :
    (ramsey n:ℝ) < n + √(n:ℝ) + 2 := by
  have a := (Nat.cast_le (α := ℝ)).mpr (parsons i)
  push_cast at a
  linarith only [a,Nat.ceil_lt_add_one (sqrt_nonneg (n:ℝ))]
#print axioms lower_real
#print axioms loss_identity
#print axioms prime_error
#print axioms upper_real
end Bounds552.Plane
