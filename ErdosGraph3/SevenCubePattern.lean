import ErdosGraph3.SquaresSix

/-!
# The seven-vertex subgraph of the cube

Take a central vertex x and its neighbours a,b,c. The other
three vertices are distinct witnesses for the pairs ab,ac,bc.
The resulting graph is Q₃ with its antipode to x removed.
It has seven vertices and nine edges. Copies need not be induced.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b c u v w x y z : V}

variable [Fintype V] {S T : Finset V}

def corner : SimpleGraph (Fin 7) :=
  edge 0 1 ⊔ edge 0 2 ⊔ edge 0 3 ⊔ edge 1 4 ⊔ edge 2 4 ⊔
    edge 1 5 ⊔ edge 3 5 ⊔ edge 2 6 ⊔ edge 3 6

lemma corner_size : corner.edgeSet.ncard = 9 := by
  let E : Finset (Sym2 (Fin 7)) :=
    {s(0,1),s(0,2),s(0,3),s(1,4),s(2,4),s(1,5),s(3,5),s(2,6),s(3,6)}
  have h : corner.edgeSet = (E : Set (Sym2 (Fin 7))) := by
    simp only [corner,edgeSet_sup]
    repeat rw [edgeSet_edge_of_ne (by decide)]
    ext e
    simp only [Set.mem_union,Set.mem_singleton_iff,mem_coe,E,mem_insert,mem_singleton]
    tauto
  rw [h,Set.ncard_coe_finset]
  decide

def Apart (a b c : V) := a ≠ b ∧ a ≠ c ∧ b ≠ c

set_option maxHeartbeats 500000 in
theorem corner_copy (xa : G.Adj x a) (xb : G.Adj x b) (xc : G.Adj x c)
    (abc : Apart a b c) (uvw : Apart u v w) (ux : u ≠ x) (vx : v ≠ x) (wx : w ≠ x)
    (au : u ∈ joint G a b) (av : v ∈ joint G a c) (bw : w ∈ joint G b c)
    (uc : u ≠ c) (vb : v ≠ b) (wa : w ≠ a) : corner ⊑ G := by
  obtain ⟨a₁,b₁⟩ := mem_joint.mp au
  obtain ⟨a₂,c₂⟩ := mem_joint.mp av
  obtain ⟨b₃,c₃⟩ := mem_joint.mp bw
  let f : Fin 7 → V := ![x,a,b,c,u,v,w]
  have inj : Function.Injective f := by
    have a₀ := xa.ne
    have b₀ := xb.ne
    have c₀ := xc.ne
    have n₁ := a₁.ne
    have n₂ := b₁.ne
    have n₃ := a₂.ne
    have n₄ := c₂.ne
    have n₅ := b₃.ne
    have n₆ := c₃.ne
    unfold Apart at abc uvw
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f] <;> grind
  refine isContained_iff_exists_le_comap.mpr ⟨⟨f,inj⟩,?_⟩
  simp only [corner,sup_le_iff,edge_le_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨.inr xa,.inr xb⟩,.inr xc⟩,.inr a₁⟩,.inr b₁⟩,.inr a₂⟩,
    .inr c₂⟩,.inr b₃⟩,.inr c₃⟩

def triple (G : SimpleGraph V) (a b c : V) := joint G a b ∩ ns G c

@[simp] lemma mem_triple : x ∈ triple G a b c ↔ G.Adj a x ∧ G.Adj b x ∧ G.Adj c x := by
  simp [triple,and_assoc]

#print axioms corner_size
#print axioms corner_copy
end Bounds766.Seven
