import ErdosGraph3.SevenLeafCost
import ErdosGraph3.SevenDoubleWindow

/-!
# A diagonal recurrence and strict increase at (7,8)

Adding a leaf to a minimizer gives a bound along each diagonal.
For the eight-edge candidate on seven vertices we attach the leaf
to the two-square book. This preserves its upper coefficient.
-/

noncomputable section
namespace Bounds766.Leaf
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open scoped ENat
open Bounds766.FieldGraph Bounds766.Seven
variable {n k l : ℕ}

theorem diagonal (n : ℕ) (p : 1 ≤ l) (h : l ≤ k.choose 2) :
    minExtremalNumber n (k+1) (l+1) ≤
      minExtremalNumber n k l + ((k-1)*n : ℕ) := by
  obtain ⟨H,e,t⟩ := minimum n h
  have hp : H ≠ ⊥ := by
    rintro rfl
    simp at e
    omega
  obtain ⟨a,b,ab⟩ := ne_bot_iff_exists_adj.mp hp
  have q := attached_size H a
  rw [e] at q
  rw [← t]
  exact (by_pattern n q).trans (by exact_mod_cast leaf_bound ab n)

theorem eight_bound (n : ℕ) :
    ((minExtremalNumber n 7 8).toNat:ℝ) ≤
      (2-Real.sqrt 2)*n*Real.sqrt n+19*n := by
  obtain ⟨H,_,t⟩ := minimum n (k := 7) (l := 8) (by decide)
  obtain ⟨q,e,b,_⟩ := erdos_766_6_7 n
  have h := diagonal (k := 6) (l := 7) n (by decide) (by decide)
  rw [← t,← e] at h
  have s : extremalNumber n H ≤ q+5*n := by exact_mod_cast h
  rw [← t,ENat.toNat_natCast]
  exact (Nat.cast_le.mpr s).trans (by push_cast; linarith)

lemma eight_numeric (h : 160000*1000^2 ≤ n) :
    ((minExtremalNumber n 7 8).toNat:ℝ) ≤ 59/100*n*Real.sqrt n := by
  have t : (400000:ℝ)^2 ≤ n := by exact_mod_cast (show 400000^2 ≤ n by omega)
  have u : (400000:ℝ) ≤ Real.sqrt n := by
    nlinarith [Real.sqrt_nonneg n,Real.sq_sqrt (Nat.cast_nonneg n)]
  have r : (1411:ℝ)/1000 ≤ Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
  apply (eight_bound n).trans
  have v : (2-Real.sqrt 2)*Real.sqrt n + 19 ≤ 59/100*Real.sqrt n := by
    nlinarith [Real.sqrt_nonneg n]
  linarith only [mul_le_mul_of_nonneg_right v (Nat.cast_nonneg n)]

theorem erdos_766_eight_nine (h : 4*largeOrder ≤ n) :
    ((minExtremalNumber n 7 8).toNat:ℝ)+(n:ℝ)*Real.sqrt n/100 ≤
      (minExtremalNumber n 7 9).toNat := by
  have u := eight_numeric ((by decide : 160000*1000^2 ≤ 4*largeOrder).trans h)
  linarith only [u,nine_all h]

theorem eight_lt_nine (h : 4*largeOrder ≤ n) :
    minExtremalNumber n 7 8 < minExtremalNumber n 7 9 := by
  obtain ⟨G,_,g⟩ := minimum n (k := 7) (l := 8) (by decide)
  obtain ⟨H,_,t⟩ := minimum n (k := 7) (l := 9) (by decide)
  have p : 0 < n := lt_of_lt_of_le (by decide : 0 < 4*largeOrder) h
  have b := erdos_766_eight_nine h
  rw [← g,← t,ENat.toNat_natCast,ENat.toNat_natCast] at b
  have u : (extremalNumber n G:ℝ) < extremalNumber n H :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) b
  rw [←g,←t]
  exact_mod_cast u

#print axioms diagonal
#print axioms eight_bound
#print axioms erdos_766_eight_nine
#print axioms eight_lt_nine
end Bounds766.Leaf
