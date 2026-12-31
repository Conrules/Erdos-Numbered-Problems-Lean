import ErdosGraph3.ShadowEnergyBound

/-!
# A finite approximation by averages of shadow rows

We approximate the adjacency matrix by a bounded number
of different rows, keeping each original column. The fit
is maximized by taking the exact columnwise means within
each class of rows.
-/

noncomputable section
namespace Bounds1178.Rows
open Finset SimpleGraph Bounds810 Bounds1178.Energy Filter
open scoped Classical

variable {V X : Type} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {L : V → X} {A : Finset V} {W U : V → V → ℝ} {f g : V → ℝ}
  {h k n : ℕ} {δ ε b : ℝ}

def cell (L : V → X) (i : X) : Finset V := univ.filter fun x => L x = i

@[simp] lemma mem_cell {x : V} {i : X} : x ∈ cell L i ↔ L x = i := by
  simp [cell]

def rows (G : SimpleGraph V) (L : V → X) (x y : V) :=
  mean G (cell L (L x)) y

def UnitBox (W : V → V → ℝ) : Prop := ∀ x y, 0 ≤ W x y ∧ W x y ≤ 1

lemma rows_unit (G : SimpleGraph V) (L : V → X) : UnitBox (rows G L) :=
  fun _ _ => mean_unit _ _ _

omit [Fintype V] in
lemma adj_unit (G : SimpleGraph V) : UnitBox (unitAt G.Adj) :=
  fun x y => ⟨unit_nn G x y,unit_le G x y⟩

def fit (G : SimpleGraph V) (W : V → V → ℝ) : ℝ :=
  ∑ x, score G 0 1 (W x) x

lemma fit_upper (G : SimpleGraph V) (W : V → V → ℝ) :
    fit G W ≤ (order V)^2 := by
  have t (x : V) : score G 0 1 (W x) x ≤ order V :=
    (sum_le_sum (s := univ) fun y _ => entry_le G _ _ (W x) x y).trans (by simp [order])
  exact (sum_le_sum (s := univ) fun x _ => t x).trans (by simp [order,sq])

variable [Fintype X]

lemma partition (L : V → X) (f : V → ℝ) :
    ∑ x, f x = ∑ i, ∑ x ∈ cell L i, f x := by
  exact (sum_fiberwise univ L f).symm

lemma compute (G : SimpleGraph V) (L : V → X) (C : X → V → ℝ) :
    fit G (fun x => C (L x)) = ∑ i, ∑ x ∈ cell L i, score G 0 1 (C i) x := by
  rw [fit,partition L]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x t => by rw [mem_cell.mp t]

lemma fit_best (G : SimpleGraph V) (L : V → X) (C : X → V → ℝ) :
    fit G (fun x => C (L x)) ≤ fit G (rows G L) := by
  rw [compute]
  change _ ≤ fit G (fun x => mean G (cell L (L x)))
  rw [compute G L (fun i => mean G (cell L i))]
  exact sum_le_sum fun i _ => best G 0 1 (C i) _

lemma fit_nn (G : SimpleGraph V) (L : V → X) : 0 ≤ fit G (rows G L) := by
  refine le_trans ?_ (fit_best G L (fun _ _ => 0))
  simp [fit,score,entry,rate]

#print axioms rows_unit
#print axioms fit_upper
#print axioms partition
#print axioms fit_best
#print axioms fit_nn
end Bounds1178.Rows
