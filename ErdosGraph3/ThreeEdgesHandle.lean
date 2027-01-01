import ErdosGraph3.ThreeEdgesSingle

/-!
# Two edges to the core leave a forest

With at most one edge left over, all remaining vertices
can be added in the order used by the two-neighbour theorem.
-/

noncomputable section
namespace Bounds545.Three
open Finset SimpleGraph Bounds87 Bounds545.Forest Bounds545.Sparse RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}


lemma one_left (i : Disjoint A B) (h : edges G (A ∪ B) ≤ edges G A+1) :
    Grows G A B := by
  refine Bridge.forest_two i (by omega) ?_
  intro v j
  have t := edges_mono G (insert_subset (mem_union_right A j) subset_union_left)
  rw [add_edges G (show v ∉ A from fun m => disjoint_left.mp i m j)] at t
  omega

lemma handle (i : Disjoint A B) (s : #B+1 < #A) (x₁ : x ∈ B)
    (h : edges G (A ∪ B) ≤ edges G A+3) (t : Bounds567.deg G A x = 2) :
    Bridge.Handle G A B := by
  obtain ⟨y,a,b⟩ := Bridge.anchor t.ge t.le
  have l : x ∉ A := fun j => disjoint_left.mp i j x₁
  refine ⟨i,s,x,x₁,y,a,b,one_left ?_ ?_⟩
  · rw [disjoint_insert_left]
    exact ⟨notMem_erase _ _,i.mono_right (erase_subset _ _)⟩
  rw [insert_union,←union_insert,insert_erase x₁,add_edges G l,t]
  omega

variable [Fintype V] [DecidableRel G.Adj]

lemma spent (p : ∀ v, 0 < G.degree v) (h : G.edgeSet.ncard ≤ edges G A) :
    A = univ := by
  have a := (outside (A := A) (t := 0) h p).2
  have : #Aᶜ = 0 := by omega
  simpa using card_eq_zero.mp this

theorem high (l : 128 ≤ n) (k : #A = n) (w : t ≤ 3) (p : ∀ v, 0 < G.degree v)
    (b : G.edgeSet.ncard ≤ edges G A + t) (u : x ∉ A) (q : 2 ≤ Bounds567.deg G A x) :
    diagonalGraphRamsey G ≤ diagonalGraphRamsey (knPlusTEdges n t) := by
  have v := parts G (insert x A)
  have e := add_edges G u
  have o := (outside (A := A) b p).2
  have j : x ∈ Aᶜ := mem_compl.mpr u
  by_cases a : Bounds567.deg G A x = 2
  · have y := parts G (A ∪ Aᶜ)
    have g := handle disjoint_compl_right (by omega) j
      (by omega : edges G (A ∪ Aᶜ) ≤ edges G A + 3) a
    exact le_trans (Bridge.paired g g k k l (union_compl A) (union_compl A))
      (target_lower n t)
  have z := spent (A := insert x A) p (by omega)
  have s : Aᶜ = {x} := by
    ext r
    have h : r ∈ insert x A := z.symm ▸ mem_univ _
    rw [mem_insert] at h
    rw [mem_compl,mem_singleton]
    exact ⟨fun m => h.resolve_right m,fun f => f.symm ▸ u⟩
  exact single k s (by omega) (by omega)

#print axioms one_left
#print axioms handle
#print axioms spent
#print axioms high
end Bounds545.Three
