import ErdosGraph3.SkewEntropyStep

/-!
# A binomial mode

Before the chosen mode the successive terms increase weakly.
After it they decrease weakly.
-/

noncomputable section
namespace Bounds563.Entropy
open Finset Real Filter Bounds563 Bounds563.Select
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

lemma mode_le (t : ℕ) (h : 0 < p) (q : p < 1) : mode t p ≤ t := by
  apply Nat.le_of_lt_succ
  unfold mode
  rw [Nat.floor_lt (by positivity)]
  push_cast
  exact mul_lt_of_lt_one_right (by positivity) q

lemma low (t : ℕ) (h : 0 < p) : (mode t p:ℝ) ≤ (t+1)*p :=
  Nat.floor_le (by positivity)

lemma high (t : ℕ) (p : ℝ) : ((t:ℝ)+1)*p < mode t p + 1 :=
  Nat.lt_floor_add_one _

lemma weight_nonneg (t j : ℕ) (h : 0 < p) (q : p < 1) : 0 ≤ weight t p j := by
  have f := sub_pos.mpr q
  unfold weight
  positivity

lemma left (h : 0 < p) (q : p < 1) (u : j < mode t p) :
    weight t p j ≤ weight t p (j+1) := by
  have l : (j:ℝ)+1 ≤ mode t p := by exact_mod_cast u
  have v := mul_nonneg (weight_nonneg t j h q) (sub_nonneg.mpr (l.trans (low t h)))
  rw [←adjacent (u.trans_le (mode_le t h q))] at v
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left v (sub_pos.mpr q))
    (by positivity))

lemma right (h : 0 < p) (q : p < 1) (u : mode t p ≤ j) (v : j < t) :
    weight t p (j+1) ≤ weight t p j := by
  have l : (mode t p:ℝ) ≤ j := by exact_mod_cast u
  have f := mul_nonpos_of_nonneg_of_nonpos (weight_nonneg t j h q)
    (sub_nonpos.mpr (show ((t:ℝ)+1)*p ≤ j+1 by linarith only [high t p,l]))
  rw [←adjacent v] at f
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left (nonpos_of_mul_nonpos_left f (sub_pos.mpr q))
    (by positivity))
#print axioms mode_le
#print axioms left
#print axioms right
end Bounds563.Entropy
