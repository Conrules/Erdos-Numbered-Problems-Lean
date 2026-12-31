import ErdosGraph3.EvenStarRatio

/-!
# Paying for each round

At each step round down n/d, keeping one extra position per
half to cover rounding. A fixed cost suffices for the initial
small cases and vanishes in the asymptotic coefficient.
-/

noncomputable section
namespace Bounds555.Star
open Finset SimpleGraph Bounds572
open Function (Injective Embedding)
open scoped Classical

variable {V W C : Type} {d k m n q : ℕ}

open Filter Real
open scoped Topology

variable {a b c : ℝ}

theorem cost [NeZero d] (z : 2 ≤ d) (u : d ≤ 5) (w : (gain d)⁻¹ < a) :
    ∃ K : ℕ, ∀ n : ℕ, ∃ k : ℕ, Admits d (2*(n+1)) k ∧
      (k:ℝ) ≤ a*(n:ℝ)^(power 4) + K := by
  obtain ⟨b,e,r⟩ := choose z w
  obtain ⟨N,y⟩ := eventually_atTop.1 (prime 4 e)
  have s := (inv_pos.mpr (gain_pos z)).trans w
  have t : 0 < d := by omega
  refine ⟨2*(d*N+1),?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases g : n ≤ d*N
    · refine ⟨_,stars z _,?_⟩
      refine (show (↑(2*(n+1):ℕ):ℝ) ≤ ↑(2*(d*N+1):ℕ) by
        exact_mod_cast (show 2*(n+1) ≤ 2*(d*N+1) by omega)).trans ?_
      exact le_add_of_nonneg_left (by positivity)
    obtain ⟨k,c,hk⟩ := ih (n/d) (Nat.div_lt_self (by omega) z)
    obtain ⟨p,x,v,l⟩ := y (n/d) ((Nat.le_div_iff_mul_le t).mpr (by
      rw [mul_comm]; omega))
    have j := step z u ((isPrimePow_nat_iff p).mpr ⟨p,1,x,by decide,pow_one p⟩) v c
    have o : n+1 ≤ d*(n/d+1) := by
      rw [mul_comm]
      exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul t).mp (Nat.lt_succ_self _))
    refine ⟨d*p^4+k,j.mono (by rw [mul_left_comm d]; exact Nat.mul_le_mul_left 2 o) le_rfl,?_⟩
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    have h := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (d:ℝ))
    linarith only [hk,h,smaller_cost r s n]

theorem budget [NeZero d] (z : 2 ≤ d) (u : d ≤ 5) (w : (gain d)⁻¹ < a) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, Admits d (2*(n+1)) k ∧ (k:ℝ) ≤ a*(n:ℝ)^(power 4) := by
  obtain ⟨b,e,i⟩ := exists_between w
  obtain ⟨K,y⟩ := cost z u e
  have l : Tendsto (fun n : ℕ => (n:ℝ)^(power 4)) atTop atTop :=
    (tendsto_rpow_atTop (power_pos (by decide : 0 < 4))).comp tendsto_natCast_atTop_atTop
  filter_upwards [(l.const_mul_atTop (sub_pos.mpr i)).eventually
    (eventually_ge_atTop (K:ℝ))] with n j
  obtain ⟨k,c,b⟩ := y n
  exact ⟨k,c,by linarith only [b,j]⟩
#print axioms cost
#print axioms budget
end Bounds555.Star
