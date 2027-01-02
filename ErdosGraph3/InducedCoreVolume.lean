import ErdosGraph3.InducedCoreCounts

/-!
# A constant edge excess from the irregular Moore bound

Apply the odd girth inequality proved for Erdős 667. Its linear
Bernoulli estimate suffices when the order is bounded by 36(r−1)
and there is no cycle of length at most 2r.
-/

noncomputable section
namespace Bounds614
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Bounds667.Growth (avg avg_two odd_girth mass_avg mass_eq)

lemma series {b : ℝ} (h : 2 ≤ b) (r : ℕ) :
    (b-2)*r*(r-1:ℝ) ≤ 2*∑ i ∈ range r, (b-1)^i := by
  induction r with
  | zero => simp
  | succ r ih =>
    have w := one_add_mul_le_pow (show -2 ≤ b-2 by linarith) r
    rw [show 1+(b-2) = b-1 by ring] at w
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih,w]

lemma excess (h : Sparse G S (2*r)) (f : Floor G S 2) (i : S.Nonempty) :
    ((#(edges G S):ℝ)-#S)*2*r*(r-1:ℝ) ≤ (#S:ℝ)^2 := by
  let b := avg G S
  have t : 2 ≤ b := avg_two f i
  have q := series t r
  have v := odd_girth h f i (le_refl _)
  have j : 0 ≤ ∑ a ∈ range r, (b-1)^a :=
    sum_nonneg (fun _ _ => pow_nonneg (by linarith) _)
  have l : (b-2)*r*(r-1:ℝ) ≤ (#S:ℝ) := by
    change 1 + b * (∑ a ∈ range r, (b-1)^a) ≤ (#S:ℝ) at v
    linarith only [q,v,mul_le_mul_of_nonneg_right t j]
  have d : (#S:ℝ)*(b-2) = 2*((#(edges G S):ℝ)-#S) := by
    unfold b
    rw [mul_sub,mass_avg G i,mass_eq]
    ring
  have w := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (#S))
  rw [←mul_assoc,←mul_assoc,d] at w
  linarith only [w]

lemma small_excess (h : Sparse G S (2*r)) (f : Floor G S 2) (i : S.Nonempty)
    (b : #S + 36 ≤ 36*r) : #(edges G S) ≤ #S+648 := by
  have q : (#S:ℝ) + 36 ≤ 36*r := by exact_mod_cast b
  have e : (0:ℝ) < #S := by exact_mod_cast card_pos.mpr i
  have u : (0:ℝ) < r-1 := by linarith
  have a := pow_le_pow_left₀ e.le (show (#S:ℝ) ≤ 36*(r-1:ℝ) by linarith) 2
  have w : (#(edges G S):ℝ) ≤ #S+648 := by
    apply le_of_mul_le_mul_right _ (show 0 < (r-1:ℝ)^2 by positivity)
    have j : 0 ≤ (#(edges G S):ℝ)-#S := by
      have t := mul_le_mul_of_nonneg_left (avg_two f i) e.le
      rw [mass_avg G i,mass_eq] at t
      linarith
    linarith only [excess h f i,a,mul_nonneg j u.le]
  exact_mod_cast w

#print axioms series
#print axioms excess
#print axioms small_excess
end Bounds614
