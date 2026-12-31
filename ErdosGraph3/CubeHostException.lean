import ErdosGraph3.CubeHostSupport

/-!
# Exceptional blocks are isolated at a paying endpoint

Call a block heavy when it contains at least eight edges
between distinct triples. A heavy block supplies two
different common neighbours of each triple in the other
fibre. In particular an endpoint cannot have two heavy
blocks if even one has at most one outside extension.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {V U : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
  {f : V → U} {i j k l : U} {a b c x y z : V}

variable [Fintype U] {S : Finset U} {R : U → U → Prop}
  {n q d : ℕ}

def Heavy (G : SimpleGraph V) (f : V → U) (i j : U) : Prop :=
  i ≠ j ∧ #(part f i) = 3 ∧ #(part f j) = 3 ∧ 8 ≤ block G f i j

def outside (G : SimpleGraph V) (f : V → U) (i j : U) (v : V) : Prop :=
  f v ≠ j ∧ ∀ x ∈ part f i, G.Adj v x

def Single (G : SimpleGraph V) (f : V → U) (i j : U) : Prop :=
  ∀ v w, outside G f i j v → outside G f i j w → v = w

omit [Fintype U] in
lemma Heavy.swap (h : Heavy G f i j) : Heavy G f j i :=
  ⟨h.1.symm,h.2.2.1,h.2.1,by rw [swap_block]; exact h.2.2.2⟩

omit [Fintype U] in
lemma Heavy.unique (s : Single G f i j) (h : Heavy G f i k) : k = j := by
  by_contra e
  obtain ⟨a,_,b,hb,t⟩ := focus h.2.1 h.2.2.1 h.2.2.2
  obtain ⟨x,hx,y,hy,bx,by',xy⟩ := triple h.2.2.1 hb
  have u (z : V) (hz : z ∈ part f k) (bz : b ≠ z) : outside G f i j z :=
    ⟨(mem_part.mp hz).trans_ne e,fun c hc => Adj.symm <| by
      by_contra n
      exact bz (t _ hc _ hz n).2.symm⟩
  exact xy (s x y (u x hx bx) (u y hy by'))

lemma other_witness (h : 2 ≤ #(witnesses G f i)) (j : U) :
    ∃ v, outside G f i j v := by
  obtain ⟨k,hk,t⟩ := exists_mem_notMem_of_card_lt_card
    (show #({j} : Finset U) < #(witnesses G f i) by rw [card_singleton]; omega)
  obtain ⟨v,e,z⟩ := mem_witnesses.mp hk
  exact ⟨v,e.trans_ne (show k ≠ j by simpa using t),z⟩

lemma Single.small (s : Single G f i j) : #(witnesses G f i) ≤ 2 := by
  by_cases t : ∃ v, outside G f i j v
  · obtain ⟨v,h⟩ := t
    apply le_trans (b := #({j,f v} : Finset U)) _ card_le_two
    apply card_le_card
    intro k hk
    obtain ⟨w,e,z⟩ := mem_witnesses.mp hk
    rcases eq_or_ne k j with rfl|g
    · simp
    exact mem_insert_of_mem (mem_singleton.mpr (e.symm.trans
      (congrArg f (s _ _ ⟨e.trans_ne g,z⟩ h))))
  by_contra! u
  exact t (other_witness (by omega) j)

#print axioms Heavy.unique
#print axioms other_witness
#print axioms Single.small
end Bounds576.Host
