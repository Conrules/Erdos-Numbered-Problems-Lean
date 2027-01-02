import ErdosGraph3.BipartiteRandomLog
import ErdosGraph3.BipartiteStarOrientation

/-!
# Two-sided uniform estimates

The normalization is t k^s. The relative lower error is at most
the square root of 2(log k + s log(t k^s))/t.
All three parameters may vary.
-/

noncomputable section
namespace Bounds558.Sample
open Finset SimpleGraph Real
open scoped Classical

variable {V I E : Type} {A B : Finset V} {n m k s t j : ℕ} {z x y a b c : ℝ}

open Moment (R forced ceiling)

def ratio (k s t : ℕ) : ℝ := (R k s t:ℝ) / ((t:ℝ)*k^s)

theorem left (a : 1 ≤ k) (b : 1 ≤ s) (p : 1 ≤ t) :
    1-√(2*cost k s t/t) ≤ ratio k s t := by
  have q : 0 < (t:ℝ)*(k:ℝ)^s := by positivity
  have u : 1 ≤ R k s t := b.trans ((Nat.le_add_right s t).trans (Star.size a b p))
  by_cases d : 0 ≤ 1-ratio k s t
  · have v : (R k s t:ℝ) ≤ (1-(1-ratio k s t))*((t:ℝ)*k^s) := by
      rw [sub_sub_cancel,ratio,div_mul_cancel₀ _ q.ne']
    have e := deficit (forced a b p) a u d v
    have y : 1-ratio k s t ≤ √(2*cost k s t/t) := by
      apply le_sqrt_of_sq_le
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact e
    linarith
  linarith [sqrt_nonneg (2*cost k s t/t)]

theorem explicit (a : 1 ≤ k) (b : 1 ≤ s) (p : 1 ≤ t) :
    R k s t ≤ t*k^s + k*s^2 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  refine (ceiling (Moment.first a d l)).trans ?_
  have e := Nat.mul_le_mul_left (k-1) (Nat.choose_le_pow (d+1) 2)
  rw [Nat.sub_mul k 1 ((d+1)^2),one_mul] at e
  have r : 1 ≤ k^(d+1) := Nat.one_le_pow _ _ a
  have z : d+1 ≤ (d+1)^2 := by nlinarith
  have u : (d+1)^2 ≤ k*(d+1)^2 := Nat.le_mul_of_pos_left _ a
  unfold Moment.loss
  rw [Nat.succ_mul,Nat.succ_eq_add_one d]
  omega

theorem right (a : 1 ≤ k) (b : 1 ≤ s) (p : 1 ≤ t) :
    ratio k s t ≤ 1 + (s:ℝ)^2/t := by
  have e : (R k s t:ℝ) ≤ (t:ℝ)*k^s + k*(s:ℝ)^2 := by exact_mod_cast explicit a b p
  have d : (k:ℝ) ≤ (k:ℝ)^s := by exact_mod_cast Nat.le_self_pow (by omega : s ≠ 0) k
  have f : 0 < (t:ℝ) := by exact_mod_cast p
  rw [ratio,div_le_iff₀ (by positivity),add_mul,one_mul,← mul_assoc,div_mul_cancel₀ _ f.ne']
  exact e.trans (by rw [mul_comm ((s:ℝ)^2)];gcongr)

#print axioms left
#print axioms explicit
#print axioms right
end Bounds558.Sample
