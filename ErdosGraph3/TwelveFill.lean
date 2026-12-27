import ErdosGraph3.TwelveOutside
import ErdosGraph3.TwelveMark

/-!
# Lifting one completion from types to actual vertices

The labels of the three remaining rows and the two remaining
columns are determined by the final copy. The unique error
will be the edge between the first row and first column.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} {c : V → V → I} {U : I → Finset V}
variable {d : ℕ}

variable {τ : V → I} {x y : V} {z : Fin 2 → V} {r : J → V} {t : Tail I}

def endpoints (w : Lab V) := (w.1 0,w.2 0)

def names (τ : V → I) (w : Lab V) : Tail I :=
  (τ ∘ drop w.1,τ ∘ drop w.2)

def freeCols (w : Lab V) : Fin 2 → V := drop w.2

def fillCols (c : V → V → I) (U : I → Finset V) (x : V) (a : I) (t : Tail I) :=
  fun j => pool c U x (t.2 j) (L a (t.2 j))

def fillRows (c : V → V → I) (U : I → Finset V) (y : V) (b : I) (t : Tail I)
    (z : Fin 2 → V) :=
  fun i => common c U (join y z) (join b t.2) (t.1 i)

theorem fill_names (h : Correct U τ)
    (hz : ∀ j, z j ∈ fillCols c U x (τ x) t j)
    (hr : ∀ i, r i ∈ fillRows c U y (τ y) t z i) :
    names τ (make x (join y z) r) = t := by
  simp only [names,make,drop_join]
  apply Prod.ext <;> funext i
  · exact h _ _ (mem_filter.mp (hr i)).1
  · exact h _ _ (mem_filter.mp (hz i)).1

variable [Fintype V]

theorem fill_only (hc : Balanced c d) (h : Correct U τ)
    (hw : c x y ≠ L (τ x) (τ y))
    (hz : ∀ j, z j ∈ fillCols c U x (τ x) t j)
    (hr : ∀ i, r i ∈ fillRows c U y (τ y) t z i) :
    Only c τ (make x (join y z) r) (0,0) := by
  have ha (i : J) : τ (r i) = t.1 i := h _ _ (mem_filter.mp (hr i)).1
  have hb (j : Fin 2) : τ (z j) = t.2 j := h _ _ (mem_filter.mp (hz j)).1
  have hj (j : J) : τ (join y z j) = join (τ y) t.2 j := by
    induction j using Fin.cases with
    | zero => rfl
    | succ j => simp [hb]
  rintro ⟨i,j⟩
  unfold wrong paint make
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [hw]
    | succ j =>
      have hcol : c x (z j) = L (τ x) (t.2 j) := (mem_filter.mp (hz j)).2.2
      simp [hb,hcol]
  | succ i =>
    have hrow : c (r i) (join y z j) = L (t.1 i) (join (τ y) t.2 j) := by
      rw [hc.symm,symm]
      exact ((mem_filter.mp (hr i)).2 j).2
    simp [ha,hj,hrow]

def anchored (c : V → V → I) (A : Finset V) (τ : V → I) (p : V × V) :=
  fibre (marked c A τ (0,0)) endpoints p

theorem fill_copy {A : Finset V} (hc : Balanced c d) (h : Correct U τ)
    (hs : union U ⊆ A) (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
    (hw : c x y ≠ L (τ x) (τ y)) (ht : Fits (τ x) (τ y) (c x y) t)
    (hz : ∀ j, z j ∈ fillCols c U x (τ x) t j)
    (hr : ∀ i, r i ∈ fillRows c U y (τ y) t z i) :
    make x (join y z) r ∈ fibre (fibre (anchored c A τ (x,y)) (names τ) t) freeCols z := by
  have hcol (j : J) : x ≠ join y z j ∧ c x (join y z j) = first (τ x) (c x y) t j := by
    induction j using Fin.cases with
    | zero => exact ⟨ne,rfl⟩
    | succ j =>
      simp only [first,join_succ]
      exact (mem_filter.mp (hz j)).2
  have hA (j : J) : join y z j ∈ A := by
    induction j using Fin.cases with
    | zero => exact hy
    | succ j =>
      rw [join_succ]
      exact hs (inside (mem_filter.mp (hz j)).1)
  refine in_fibre.mpr ⟨in_fibre.mpr ⟨?_,fill_names h hz hr⟩,?_⟩
  · unfold anchored
    refine in_fibre.mpr ⟨mem_filter.mpr ⟨?_,fill_only hc h hw hz hr⟩,rfl⟩
    exact in_copies.mpr ⟨realize hc ht hcol hr,make_within hx hA hr hs⟩
  exact drop_join y z

#print axioms fill_copy
end Bounds811.Twelve
