import ErdosGraph3.BalancedCubicBound
import ErdosGraph3.BalancedCubicError
import ErdosGraph3.NormPairProjectInterval

/-!
# Two orders for each prime power

At order q²(q−1) every degree is q²−1. At order
(q²+1)(q−1) every degree is q². Pass to real-valued edge counts
without discarding linear or sublinear terms.
-/

noncomputable section
namespace Bounds714.Cubic
open Finset Filter Bounds1158.Matrix Real
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k q : ℕ} {x y z a b c d : ℝ}

open Bounds1158 Bounds714.Norm

def full_order (q : ℕ) := order q + (q-1)

lemma number (h : IsPrimePow q) : (2:ℝ) ≤ q := by exact_mod_cast h.two_le

theorem affine_count (h : IsPrimePow q) :
    (order q:ℝ) * ((q:ℝ)^2-1) ≤ 2*(exPair (order q) 3:ℝ) := by
  have l : 1 ≤ q^2 := Nat.one_le_pow 2 q (by have := h.two_le; omega)
  have b := Project.interval h (Nat.zero_le _)
  rw [mul_zero,zero_mul,add_zero,add_zero] at b
  have v := (Nat.cast_le (α := ℝ)).mpr b
  push_cast [Nat.cast_sub l] at v
  exact v

theorem full_count (h : IsPrimePow q) :
    (full_order q:ℝ)*(q:ℝ)^2 ≤ 2*(exPair (full_order q) 3:ℝ) := by
  have l : 1 ≤ q^2 := Nat.one_le_pow 2 q (by have := h.two_le; omega)
  have b := Project.interval h (le_refl _)
  have v := (Nat.cast_le (α := ℝ)).mpr b
  push_cast [Nat.cast_sub l] at v
  rw [full_order]
  refine le_trans ?_ v
  rw [Nat.cast_add,order,Nat.cast_mul,Nat.cast_pow]
  exact le_of_eq (by ring)

lemma affine_size (h : IsPrimePow q) :
    (q:ℝ)^3 - (scale (order q) 3 1)^3 = (q:ℝ)^2 := by
  rw [root (order q) (by decide : 0 < 3),sub_eq_iff_eq_add']
  exact_mod_cast (order_eq (show 1 ≤ q by have := h.two_le; omega)).symm

lemma full_size (h : IsPrimePow q) :
    (q:ℝ)^3 - (scale (full_order q) 3 1)^3 = (q:ℝ)^2 - q + 1 := by
  have b := affine_size h
  have t : 1 ≤ q := by have := h.two_le; omega
  rw [root (order q) (by decide : 0 < 3)] at b
  rw [root (full_order q) (by decide : 0 < 3),full_order,Nat.cast_add,
    Nat.cast_sub t,Nat.cast_one]
  linarith only [b]

#print axioms affine_count
#print axioms full_count
#print axioms affine_size
#print axioms full_size
end Bounds714.Cubic
