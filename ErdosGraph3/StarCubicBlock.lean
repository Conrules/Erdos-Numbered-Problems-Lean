import ErdosGraph3.StarCubicDiagonal

/-!
# The responsible defect components have order four

Whenever the two nonmatching defect neighbours at a vertex
are adjacent in the original graph, the four vertices of the
resulting square exhaust a component of the defect graph.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}

def block (G : SimpleGraph V) (x : V) :=
  insert x ((gap G).neighborFinset x)

def Solid (G : SimpleGraph V) (x : V) : Prop :=
  ∀ y ∈ block G x, block G y = block G x

omit [DecidableRel G.Adj] in
@[simp] lemma block_mem : y ∈ block G x ↔ y = x ∨ (gap G).Adj x y := by
  simp [block]

namespace Frame
variable (h : Frame G m)

include h

lemma block_size (x : V) : #(block G x) = 4 := by
  rw [block,card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,h.missing]

lemma block_eq (i : Link G a b) (j : Link G b c) (p : G.Adj a c) :
    block G b = {b,h.t b,a,c} := by
  have r : h.t b ≠ a := fun e => i.symm.2 (e ▸ h.edge b)
  have s : h.t b ≠ c := fun e => j.2 (e ▸ h.edge b)
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact block_mem.mpr (.inl rfl)
    · exact block_mem.mpr (.inr (h.defect _))
    · exact block_mem.mpr (.inr i.1.symm)
    · exact block_mem.mpr (.inr j.1)
  rw [h.block_size]
  simp [card_insert_of_notMem,r,s,i.1.ne.symm,j.1.ne,p.ne,(h.edge b).ne]

lemma solid (i : Link G a b) (j : Link G b c) (p : G.Adj a c) : Solid G b := by
  obtain ⟨r,s⟩ := h.close i j p
  intro y g
  rw [h.block_eq i j p] at g ⊢
  simp only [mem_insert,mem_singleton] at g
  rcases g with rfl|rfl|rfl|rfl
  · exact h.block_eq i j p
  · rw [h.block_eq r s.symm p,h.inv]
    exact insert_comm ..
  · rw [h.block_eq i.symm r (h.edge b),h.single _ _ p (h.diagonal i j p)]
    ext u
    simp only [mem_insert,mem_singleton]
    tauto
  · rw [h.block_eq j s (h.edge b),h.single _ _ p.symm (h.diagonal i j p).symm]
    ext u
    simp only [mem_insert,mem_singleton]
    tauto
end Frame
#print axioms Frame.block_eq
#print axioms Frame.solid
end Bounds552.Cubic
