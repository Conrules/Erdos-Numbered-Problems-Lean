import ErdosGraph3.LocalSphereLog

/-!
# Strict jumps from a factorization of p−1

For p = t h + 1, take the complementary edge cap r = p+t−3.
The h-th layer gives the lower bound h/(h+1). At the preceding
parameter, the local lemma bound is strictly smaller by exactly
1/((h+1)(r+1)). This gives a uniform quantitative separation.
-/

noncomputable section
namespace Bounds667.Sphere
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Growth (Floor increase)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u v w : V} {n N m k p q r t a b d i j h K : ℕ}

theorem unlock (b : 2 ≤ t) (w : t*h+1 ≤ p) (u : r+3 ≤ p+t)
    (e : r+q = p.choose 2) : (h:ℝ)/(h+1) ≤ c p q := by
  have a : Fit p r (t-1) h :=
    ⟨by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)],by omega⟩
  exact exponent a e

theorem separation (b : 2 ≤ t) (l : 1 ≤ h) (w : t*h+1 = p) (u : r+3 = p+t)
    (e : r+(q+1) = p.choose 2) :
    1 ≤ (c p (q+1) - c p q) * ((h:ℝ)+1) * (r+1) := by
  have n : 3 ≤ p := by have := Nat.mul_le_mul b l; omega
  have x := unlock b w.le u.le e
  have y := upper (q := q) (r := r+1) n (by omega) (by omega)
  rw [Nat.cast_add,Nat.cast_one] at y
  have v := (div_le_iff₀ (by positivity)).mp x
  have z := (le_div_iff₀ (by positivity)).mp y
  have t₁ : (t:ℝ)*h+1 = p := by exact_mod_cast w
  have t₂ : (r:ℝ)+3 = p+t := by exact_mod_cast u
  have s : (h:ℝ) * (r+1) = 1 + (p-2 : ℝ) * (h+1) := by
    linarith only [t₁,congrArg (fun z => z*(h:ℝ)) t₂]
  linarith only [s,mul_le_mul_of_nonneg_right v (show 0 ≤ (r:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right z (show 0 ≤ (h:ℝ)+1 by positivity)]

theorem jump (b : 2 ≤ t) (l : 1 ≤ h) (w : t*h+1 = p) (u : r+3 = p+t)
    (e : r+(q+1) = p.choose 2) : c p q < c p (q+1) := by
  have f := separation b l w u e
  by_contra! a
  have z := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) (show 0 ≤ (h:ℝ)+1 by positivity)
  linarith only [f,mul_nonpos_of_nonpos_of_nonneg z (show 0 ≤ (r:ℝ)+1 by positivity)]

#print axioms unlock
#print axioms separation
#print axioms jump
end Bounds667.Sphere
