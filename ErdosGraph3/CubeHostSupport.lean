import ErdosGraph3.CubeHostWitness
import ErdosGraph3.CubeFibresMoments

/-!
# Subgraphs on prescribed fibres

We impose only the sizes of the fibres and the support
of adjacency. The base relation may have loops. Inside
a fibre lying over a loop all simple edges are allowed.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {V U : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
  {f : V → U} {i j k l : U} {a b c x y z : V}

variable [Fintype U] {S : Finset U} {R : U → U → Prop}
  {n q d : ℕ}

def flag (S : Finset U) (i : U) : ℕ := if i ∈ S then 1 else 0

structure Supported (G : SimpleGraph V) (f : V → U) (S : Finset U)
    (R : U → U → Prop) : Prop where
  size : ∀ i, #(part f i) = 2 + flag S i
  project : ∀ ⦃x y⦄, G.Adj x y → R (f x) (f y)

omit [Fintype U] in
lemma Supported.triple (H : Supported G f S R) (t : i ∈ S) :
    #(part f i) = 3 := by rw [H.size,flag,if_pos t]

omit [Fintype U] in
lemma Supported.empty (H : Supported G f S R) (h : ¬ R i j) :
    block G f i j = 0 := by
  unfold block arcs
  apply sum_eq_zero
  intro x hx
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro y hy
  have r := H.project (mem_into.mp hy).1
  rw [mem_part.mp hx,mem_part.mp (mem_into.mp hy).2] at r
  exact h r

omit [Fintype U] in
lemma self_block (G : SimpleGraph V) (f : V → U) (i : U) :
    block G f i i ≤ #(part f i)*(#(part f i)-1) := by
  apply arcs_bound
  intro x hx
  rw [← card_erase_of_mem hx]
  exact card_le_card fun y h => mem_erase.mpr
    ⟨(mem_into.mp h).1.ne.symm,(mem_into.mp h).2⟩

lemma no_witness (r : #(part f i) = 3) (h : j ∉ witnesses G f i) :
    block G f i j ≤ #(part f j)*2 := by
  rw [swap_block]
  apply arcs_bound
  intro y hy
  by_contra! k
  have e : into G y (part f i) = part f i :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  exact h (mem_witnesses.mpr ⟨y,mem_part.mp hy,fun x hx =>
    (mem_into.mp (e.symm ▸ hx : x ∈ into G y (part f i))).1⟩)

#print axioms Supported.empty
#print axioms self_block
#print axioms no_witness
end Bounds576.Host
