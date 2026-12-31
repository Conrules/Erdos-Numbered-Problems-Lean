import ErdosGraph3.BalancedGraph
import ErdosGraph3.PartiteAnswer

/-!
# Erdős 714: logarithmic gain and a quantitative upper bound

The lower bound beats the ordinary deletion argument by a
logarithmic factor. It does not reach the proposed exponent.
The upper bound is the balanced case of Nikiforov’s inequality.
-/

noncomputable section
namespace Bounds714
open Finset SimpleGraph Filter Bounds1158 Bounds567.Packing
open scoped Classical

variable {n r t s k q : ℕ} {H : Finset (Finset (Fin n))}
  {G : SimpleGraph (Fin n)} {ε c x : ℝ}

abbrev exPair (n r : ℕ) := extremalNumber n (completePair r r)

lemma exponent_pair (p : 2 ≤ r) :
    exponent 2 r = 2 - 2/((r:ℝ)+1) := by
  have y : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have z : (0:ℝ) < (r:ℝ)^2-1 := by nlinarith
  rw [exponent,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  ring

lemma target_pair (r : ℕ) : target 2 r = 2 - 1/(r:ℝ) := by
  rw [target_eq (by decide : 2 ≤ 2),Nat.cast_ofNat]
  norm_num

theorem logarithmic (p : 2 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n:ℝ)^((2:ℝ) - 2/(r+1 : ℝ)) * (Real.log n)^(((r:ℝ)^2-1)⁻¹) ≤
        (exPair n r : ℝ) := by
  obtain ⟨c,a,b⟩ := log_lower le_rfl p
  rw [exponent_pair p,Nat.cast_pow] at b
  refine ⟨c,a,?_⟩
  filter_upwards [b] with n l
  rwa [exPair,← equivalent]

theorem furedi (p : 2 ≤ r) (n : ℕ) :
    2*(exPair n r:ℝ) ≤ (n:ℝ)^((2:ℝ) - 1/(r:ℝ)) +
      ↑(r-1 : ℕ)*(n:ℝ)^((2:ℝ)-2/(r:ℝ)) + ↑(r-2 : ℕ)*n := by
  let x := scale n r 1
  have z : 0 ≤ x := by unfold x scale; positivity
  have q : (n:ℝ) = x^r := (root n (by omega : 0 < r)).symm
  rw [exPair,← equivalent]
  refine (two p z q).trans_eq ?_
  have i : ∀ k : ℕ, k ≤ r → (n:ℝ) * x^(r-k) = (n:ℝ)^((2:ℝ)-↑k/r) := by
    intro k j
    rw [q,← pow_add,← Real.rpow_natCast,← Real.rpow_natCast x r,← Real.rpow_mul z,
      Nat.cast_add,Nat.cast_sub j]
    congr 1
    have t : (0:ℝ) < r := by positivity
    field_simp
    ring
  rw [mul_add,mul_add,mul_left_comm (n:ℝ) (↑(r-1 : ℕ):ℝ),mul_comm (n:ℝ) (↑(r-2 : ℕ):ℝ),
    i 1 (by omega),i 2 p,Nat.cast_one,Nat.cast_ofNat]

#print axioms exponent_pair
#print axioms target_pair
#print axioms logarithmic
#print axioms furedi
end Bounds714
