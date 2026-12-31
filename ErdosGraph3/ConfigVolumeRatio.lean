import ErdosGraph3.PartiteSecondAnswer
import ErdosGraph3.ConfigLinkThreshold

/-!
# Erdős 1157: the dense threshold and an integer product

To maximize a product of r nonnegative integers with sum at
most v, the candidate sizes are q and q+1 for q = ⌊v/r⌋.
A geometric majorant touches the identity at both integers.
-/

noncomputable section
namespace Bounds1157.Volume
open Finset Filter Bounds1158 Bounds1157.Sample
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}


def volume (r v : ℕ) := (v/r)^(r-v%r) * (v/r+1)^(v%r)

def ratio (q : ℕ) := 1 + 1/(q:ℝ)

lemma one_le_ratio (q : ℕ) : 1 ≤ ratio q := le_add_of_nonneg_right (by positivity)

lemma ratio_identity (p : 0 < q) : (q:ℝ)*ratio q = ↑(q+1) := by
  rw [ratio,Nat.cast_add,Nat.cast_one]
  field_simp

lemma below (p : 0 < q) (h : a ≤ b) (k : b ≤ q) :
    (a:ℝ)*(ratio q)^b ≤ (b:ℝ)*(ratio q)^a := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b i ih =>
    have s : (b:ℝ)*ratio q ≤ ↑(b+1) := by
      have z : (b:ℝ) ≤ q := by exact_mod_cast (show b ≤ q by omega)
      linarith only [ratio_identity p,mul_le_mul_of_nonneg_right z
        (sub_nonneg.mpr (one_le_ratio q)),Nat.cast_succ (R := ℝ) b,
        Nat.cast_succ (R := ℝ) q]
    have l : 0 ≤ ratio q := zero_le_one.trans (one_le_ratio q)
    rw [pow_succ,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (ih (by omega)) l).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right s (by positivity)

theorem discrete (p : 0 < q) (d : ℕ) :
    (d:ℝ)*(ratio q)^q ≤ (q:ℝ)*(ratio q)^d := by
  rcases le_total d q with h|h
  · exact below p h le_rfl
  induction d, h using Nat.le_induction with
  | base => exact le_rfl
  | succ d h ih =>
    have s : (↑(d+1):ℝ) ≤ (d:ℝ)*ratio q := by
      have z : (q:ℝ) ≤ d := by exact_mod_cast h
      linarith only [ratio_identity p,mul_le_mul_of_nonneg_right z
        (sub_nonneg.mpr (one_le_ratio q)),Nat.cast_succ (R := ℝ) d,
        Nat.cast_succ (R := ℝ) q]
    have l : 0 ≤ ratio q := zero_le_one.trans (one_le_ratio q)
    rw [pow_succ,← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih l)
    rw [mul_right_comm (d:ℝ)]
    exact mul_le_mul_of_nonneg_right s (by positivity)

#print axioms ratio_identity
#print axioms below
#print axioms discrete
end Bounds1157.Volume
