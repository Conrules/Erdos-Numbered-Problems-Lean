import ErdosGraph3.LocalGirthTotal

/-!
# Sum the packing inequalities

Average over starting vertices for odd girth and over directed
edges for even girth. The same volume works in both formulas.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

def volume (G : SimpleGraph V) (S : Finset V) (k : ℕ) :=
  ∑ i ∈ range (k+1), total G S i

def cumulative (G : SimpleGraph V) (S : Finset V) (k : ℕ) (x y : V) :=
  ∑ i ∈ range (k+1), (walks G S i x y:ℝ)

lemma volume_eq (G : SimpleGraph V) (S : Finset V) (k : ℕ) :
    (∑ x ∈ S, ∑ y ∈ near G S x, cumulative G S k x y) = volume G S k := by
  unfold volume total cumulative
  rw [sum_comm (s := range (k+1)) (t := S)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem volume_lower (f : Floor G S 2) (s : S.Nonempty) (k : ℕ) :
    mass G S * (∑ i ∈ range (k+1), (avg G S - 1)^i) ≤ volume G S k := by
  rw [mul_sum]
  exact sum_le_sum fun _ _ => total_bound f s _

theorem volume_odd (g : Sparse G S p) (l : 2*(k+1) ≤ p) :
    (#S:ℝ) + volume G S k ≤ (#S:ℝ) * #S := by
  have h (x) (i : x ∈ S) : 1 + (∑ y ∈ near G S x, cumulative G S k x y) ≤ (#S:ℝ) := by
    unfold cumulative
    exact_mod_cast at_vertex g l i
  have a := sum_le_sum h
  rwa [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,volume_eq] at a

theorem volume_even (g : Sparse G S p) (l : 2*k+1 ≤ p) :
    volume G S k + volume G S k ≤ mass G S * #S := by
  have h (x) (i : x ∈ S) (y) (j : y ∈ near G S x) :
      cumulative G S k x y + cumulative G S k y x ≤ (#S:ℝ) := by
    unfold cumulative
    exact_mod_cast at_edge g l i (mem_near.mp j).1 (mem_near.mp j).2
  have a := sum_le_sum (s := S) fun x i => sum_le_sum (h x i)
  simp only [sum_add_distrib,volume_eq,const_sum] at a
  rw [← reverse G S (cumulative G S k),volume_eq] at a
  exact a
#print axioms volume_eq
#print axioms volume_lower
#print axioms volume_odd
#print axioms volume_even
end Bounds667.Growth
