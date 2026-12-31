import ErdosGraph3.BicliqueMatrixBalance

/-!
# Adding up the column constraints

Combine the link inequalities, then sum over both colours.
-/

noncomputable section
namespace Bounds560.Matrix
open Finset Real Bounds560.Rows
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y T : Finset W} {A : V → W → Prop}
  {x y : V} {i j : W} {t u r z : ℝ} {a b m n k : ℕ}

def slope (m a : ℕ) := ((m:ℝ)-a)/4+1

theorem total (hr : 8 ≤ r) (nr : (n:ℝ) ≤ r^4)
    (h : ¬rectangle A X Y (a+2) n) :
    (∑ i ∈ Y, term a (slope #X a) #(ones A X i)) ≤
      ((#X).choose a:ℝ) * (((#X:ℝ)-a)*level r + 3*r^9) := by
  have l := sum_le_sum (s := X.powersetCard a)
    (fun _ v => on_subset hr nr h v)
  rw [sum_const,card_powersetCard,nsmul_eq_mul] at l
  refine le_trans ?_ l
  apply le_of_eq
  rw [sum_congr rfl (fun H v => contribution _ v Y A),sum_comm (s := X.powersetCard a)]
  exact sum_congr rfl fun i _ => (by_column A X i a _).symm

def flip (A : V → W → Prop) (x : V) (i : W) := ¬A x i

lemma together_total (A : V → W → Prop) (Y : Finset W) (e : #X = 2*k)
    (p : 0 ≤ (k:ℝ)-a-z) :
    (#Y:ℝ) * (2 * term a z k) ≤ (∑ i ∈ Y, term a z #(ones A X i)) +
      ∑ i ∈ Y, term a z #(ones (flip A) X i) := by
  rw [←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  refine sum_le_sum fun i _ => together ?_ p
  have f : ones (flip A) X i = {x ∈ X | ¬A x i} := by
    ext x
    unfold ones
    rw [mem_filter,mem_filter]
    rfl
  rw [f]
  exact (card_filter_add_card_filter_not (s := X) (fun x => A x i)).trans e
#print axioms total
#print axioms together_total
end Bounds560.Matrix
