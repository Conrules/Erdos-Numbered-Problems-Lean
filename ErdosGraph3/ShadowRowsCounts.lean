import ErdosGraph3.ShadowRowsBase
import ErdosGraph3.RainbowSquareMoments

/-!
# Degree moments and mixed triangle sums

The mixed count keeps the edge xy from the graph.
The entries in the two positions xz and yz can be
approximated by separate matrices. Symmetry of those
matrices is unnecessary.
-/

noncomputable section
namespace Bounds1178.Rows
open Finset SimpleGraph Bounds810 Bounds1178.Energy Filter
open scoped Classical

variable {V X : Type} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {L : V → X} {A : Finset V} {W U : V → V → ℝ} {f g : V → ℝ}
  {h k n : ℕ} {δ ε b : ℝ}

def deg (G : SimpleGraph V) (x : V) : ℝ := ∑ y, unitAt G.Adj x y
def total (G : SimpleGraph V) : ℝ := ∑ x, deg G x
def moment (G : SimpleGraph V) : ℝ := ∑ x, (deg G x)^2

def first (G : SimpleGraph V) (W : V → V → ℝ) : ℝ :=
  ∑ x, deg G x * ∑ z, W x z

def second (G : SimpleGraph V) (W : V → V → ℝ) : ℝ :=
  ∑ x, deg G x * ∑ z, (W x z)^2

def mixed (G : SimpleGraph V) (W U : V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, unitAt G.Adj x y * ∑ z, W x z * U y z

def triangles (G : SimpleGraph V) : ℝ := mixed G (unitAt G.Adj) (unitAt G.Adj)

lemma deg_nn (G : SimpleGraph V) (x : V) : 0 ≤ deg G x :=
  sum_nonneg fun y _ => unit_nn G x y

lemma deg_le (G : SimpleGraph V) (x : V) : deg G x ≤ order V :=
  (sum_le_sum (s := univ) fun y _ => unit_le G x y).trans (by simp [order])

lemma total_eq (G : SimpleGraph V) : total G = weight G.Adj univ univ := by
  rw [weight_sum]
  rfl

lemma total_le (G : SimpleGraph V) : total G ≤ (order V)^2 := by
  rw [total_eq]
  simpa only [order,sq,card_univ] using weight_le G.Adj univ univ

lemma total_sq (G : SimpleGraph V) : (total G)^2 ≤ order V * moment G := by
  simpa only [total,moment,order,card_univ] using squares univ (deg G)

lemma mixed_comm (G : SimpleGraph V) (W U : V → V → ℝ) : mixed G W U = mixed G U W := by
  unfold mixed
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  have t : unitAt G.Adj x y = unitAt G.Adj y x := by
    simp only [unitAt,G.adj_comm x y]
  rw [t]
  exact congrArg _ (sum_congr rfl fun z _ => mul_comm (W x z) (U y z))

#print axioms deg_le
#print axioms total_eq
#print axioms total_sq
#print axioms mixed_comm
end Bounds1178.Rows
