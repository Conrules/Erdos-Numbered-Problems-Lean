import ErdosGraph3.TriangleInterfaceEdge

/-!
# Forcing a complete contact with one cell

In the cell at b there is a non-neighbour of the omitted
point w. Every such non-neighbour must be joined to both
points in the cell at a.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {X A B D I J M : Finset V} {Y P Q T U : Finset W}
  {a b c d e x y z i j k : V} {u v w r s : W} {F : Finset V → Finset W}

variable (h : Rule G X H Y F)
include h

lemma Rule.opposite (p : a ∈ doubles F X) (q : b ∈ doubles F X) (e : G.Adj a b)
    (t : Hidden G X F B w) (i : w ∈ Y) (m : a ∉ B) (n : b ∉ B) :
    ∃ v ∈ cell F b, Hᶜ.Adj w v := by
  have z := h.edge p q e t i m n
  let P := insert w (cell F a ∪ cell F b)
  have a₁ : cell F a ⊆ P := subset_union_left.trans (subset_insert _ _)
  have b₁ : cell F b ⊆ P := subset_union_right.trans (subset_insert _ _)
  obtain ⟨u,j,g⟩ := sees_two z a₁ (h.cell_ind (original p)) (size p) (mem_insert_self _ _)
    (fun l => m (t.label (original p) l))
  obtain ⟨v,r,f⟩ := sees_two z b₁ (h.cell_ind (original q)) (size q) (a₁ j)
    (disjoint_left.mp (h.cells (original p) (original q) e.ne) j)
  refine ⟨v,r,fun s => n (t.label (original q) (s.symm ▸ r)),?_⟩
  exact apart h.fresh (h.cell_sub (original p) j) i (h.cell_sub (original q) r) g.symm f

theorem Rule.saturated (p : a ∈ doubles F X) (q : b ∈ doubles F X) (e : G.Adj a b)
    (t : Hidden G X F B w) (i : w ∈ Y) (m : a ∉ B) (n : b ∉ B)
    (j : v ∈ cell F b) (s : Hᶜ.Adj w v) (g : u ∈ cell F a) : H.Adj v u := by
  have z := h.edge p q e t i m n
  let P := insert w (cell F a ∪ cell F b)
  have a₁ : cell F a ⊆ P := subset_union_left.trans (subset_insert _ _)
  have b₁ : cell F b ⊆ P := subset_union_right.trans (subset_insert _ _)
  have c : w ∈ P := mem_insert_self _ _
  obtain ⟨r,l,d⟩ := sees_two z b₁ (h.cell_ind (original q)) (size q) c
    (fun f => n (t.label (original q) f))
  have a₂ := h.cells (original p) (original q) e.ne
  by_contra y
  have o : Hᶜ.Adj v u :=
    ⟨fun r => disjoint_left.mp a₂ g (r ▸ j),y⟩
  have f := opp z (b₁ j) c (a₁ g) s.symm o (fun r => m (t.label (original p) (r.symm ▸ g)))
  have b := (h.cell_ind (original q)) j l (fun r => s.2 (r.symm ▸ d))
  have a := opp z (b₁ j) (a₁ g) (b₁ l) o b (fun r => disjoint_left.mp a₂ g (r.symm ▸ l))
  exact apart h.fresh i (h.cell_sub (original p) g) (h.cell_sub (original q) l) f d a

#print axioms Rule.opposite
#print axioms Rule.saturated
end Bounds544.Interface
