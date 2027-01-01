import ErdosGraph3.BurrTailHandle

/-!
# An extra edge and a common neighbour

Suppose a connected component contains the core and
has excess at most one over the minimum number of
edges needed to attach all its other vertices. If a
vertex outside the core has two neighbours in it, the
rest has to be a rooted forest.
-/

noncomputable section
namespace Bounds545.Bridge
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}


open Sparse

lemma anchor (q : 2 ≤ Bounds567.deg G A x) (b : Bounds567.deg G A x ≤ 2) :
    ∃ y ∈ A, End G (A.erase y) x := by
  obtain ⟨y,l⟩ := card_pos.mp (show 0 < #(Bounds567.near G A x) from lt_of_lt_of_le
    (by decide : 0 < 2) q)
  obtain ⟨i,g⟩ := Bounds567.mem_near.mp l
  have v := increase G (notMem_erase y A) x
  rw [insert_erase i,if_pos g.symm] at v
  exact ⟨y,i,end_size.mpr (by omega)⟩

theorem one (i : A ⊆ P) (j : Separate G P) (r : Rooted G A P)
    (a : x ∈ P \ A) (q : 2 ≤ Bounds567.deg G A x)
    (h : edges G P ≤ edges G A + #(P \ A) + 1)
    (p : edges G P < edges G A + #A) : Handle G A (P \ A) := by
  have s : insert x A ⊆ P := insert_subset (mem_sdiff.mp a).1 i
  have z : Rooted G (insert x A) P := by
    intro y m
    obtain ⟨y',b,e⟩ := r y m
    exact ⟨y',mem_insert_of_mem b,e⟩
  obtain ⟨c,v⟩ := count j z s
  have e : P \ insert x A = (P \ A).erase x := by ext; simp; tauto
  rw [e,add_edges G (mem_sdiff.mp a).2] at c v
  have := card_erase_add_one a
  obtain ⟨y,u,l⟩ := anchor q (by omega)
  exact ⟨sdiff_disjoint.symm,by omega,x,a,y,u,l,v (by omega)⟩

#print axioms anchor
#print axioms one
end Bounds545.Bridge
