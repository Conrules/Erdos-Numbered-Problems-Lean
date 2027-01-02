import ErdosGraph3.LocalGirthPeel

/-!
# Clique size at the penultimate parameter of Erdős 667

Apply the degree-sensitive independence bound with at most p−1
triangles per edge in the complementary graph. The finite result
keeps a logarithmic improvement.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

open Bounds159.Weight (f shifted order excess excess_eq excess_nonneg unit)

theorem guarantee (a : Allow (p+2) k m) (i : 1 ≤ p)
    (b : 1 ≤ k) (l : 1 ≤ d) (w : p ≤ d+1) (v : n ≤ m*d^k) :
    (n:ℝ) * f p (d+1) ≤ H (p+2) ((p+1).choose 2) n := by
  have r : p+1 + (p+1).choose 2 = (p+2).choose 2 := by rw [last_count,add_comm]
  obtain ⟨G,h,g⟩ := extremal r n
  have t := degree_sum (S := univ) (p := p+2) h a b l (by omega : p+2 ≤ d+3)
    (by simpa only [card_univ,Fintype.card_fin])
  simpa only [card_univ,Fintype.card_fin] using order (h.book (by omega) univ) g (by omega) t

theorem elementary (a : Allow (p+2) k m) (i : 1 ≤ p)
    (b : 1 ≤ k) (l : 1 ≤ d) (w : p ≤ d+1) (v : n ≤ m*d^k) :
    n ≤ (d+2) * H (p+2) ((p+1).choose 2) n := by
  have s := mul_le_mul_of_nonneg_left (unit p (d+1)) (Nat.cast_nonneg (α := ℝ) n)
  have t := mul_le_mul_of_nonneg_left (guarantee a i b l w v)
    (show 0 ≤ (↑(d+1:ℕ):ℝ) + 1 by positivity)
  have j : (n:ℝ) ≤ (↑(d+1:ℕ)+1) * H (p+2) ((p+1).choose 2) n := by
    linarith only [s,t]
  exact_mod_cast j

theorem logarithmic (a : Allow (p+2) k m) (i : 1 ≤ p)
    (b : 1 ≤ k) (l : 1 ≤ d) (w : p ≤ d+1) (v : n ≤ m*d^k) :
    (n:ℝ) * log (((d:ℝ)+3)/(p+2)) ≤
      (d+1-(p:ℝ)) * H (p+2) ((p+1).choose 2) n := by
  have s := mul_le_mul_of_nonneg_left (shifted w) (Nat.cast_nonneg (α := ℝ) n)
  have t := mul_le_mul_of_nonneg_left (guarantee a i b l w v) (excess_nonneg p (d+1))
  rw [excess_eq w,Nat.cast_add,Nat.cast_one,add_assoc,show (1:ℝ)+2=3 by norm_num] at s
  rw [excess_eq w,Nat.cast_add,Nat.cast_one] at t
  linarith only [s,t]
#print axioms guarantee
#print axioms elementary
#print axioms logarithmic
end Bounds667.Growth
