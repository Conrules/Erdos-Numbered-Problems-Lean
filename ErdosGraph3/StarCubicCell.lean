import ErdosGraph3.StarCubicMass
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Averaging on connected components of the defect graph

The components are used both as sets of vertices and to
form a projection with rational entries. Every vertex in
a complete component sees exactly its own block.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y z : V}

def cell (G : SimpleGraph V) (x : V) :=
  univ.filter ((gap G).Reachable x)

omit [Fintype V] in
lemma spread {H : SimpleGraph V} {p : V → Prop} (step : ∀ a b, H.Adj a b → p a → p b)
    (u : H.Reachable x y) (i : p x) : p y := by
  obtain ⟨w⟩ := u
  induction w with
  | nil => exact i
  | @cons a b c e _ ih => exact ih (step a b e i)

@[simp] lemma in_cell : y ∈ cell G x ↔ (gap G).Reachable x y := by simp [cell]

@[simp] lemma self (G : SimpleGraph V) (x : V) : x ∈ cell G x :=
  in_cell.mpr .rfl

lemma swap (a : y ∈ cell G x) : x ∈ cell G y :=
  in_cell.mpr (in_cell.mp a).symm

lemma same (a : y ∈ cell G x) : cell G x = cell G y := by
  ext z
  have t := in_cell.mp a
  rw [in_cell,in_cell]
  exact ⟨fun u => t.symm.trans u,t.trans⟩

lemma across (a : (gap G).Adj x y) : cell G x = cell G y :=
  same (in_cell.mpr a.reachable)

lemma solid_cell (g : Solid G x) : cell G x = block G x := by
  ext y
  rw [in_cell]
  constructor
  · intro a
    refine spread (p := fun z => z ∈ block G x) ?_ a (by simp)
    intro i j e u
    rw [← g i u]
    exact block_mem.mpr (.inr e)
  intro a
  rcases block_mem.mp a with rfl|e
  · exact .rfl
  exact e.reachable

lemma cell_pos (G : SimpleGraph V) (x : V) : 0 < (#(cell G x):ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x,self G x⟩)

def E (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun x y => if y ∈ cell G x then (#(cell G x):ℝ)⁻¹ else 0

lemma entry (G : SimpleGraph V) (x y : V) :
    E G x y = if y ∈ cell G x then (#(cell G x):ℝ)⁻¹ else 0 := rfl

lemma column (G : SimpleGraph V) (x y : V) :
    E G x y = if x ∈ cell G y then (#(cell G y):ℝ)⁻¹ else 0 := by
  rw [entry]
  by_cases u : y ∈ cell G x
  · rw [if_pos u,if_pos (swap u),same u]
  rw [if_neg u,if_neg (mt swap u)]
#print axioms solid_cell
#print axioms column
end Bounds552.Cubic
