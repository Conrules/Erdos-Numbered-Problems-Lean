import ErdosGraph3.BurrTailDelete
import ErdosGraph3.BurrTailExact

/-!
# Two arbitrary edges outside any n-vertex set

No restriction is needed on how the last two edges
are distributed. Under the no-isolates assumption
there are at most four exterior vertices.
-/

noncomputable section
namespace Bounds545.Bridge
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}


open Sparse Bounds87

theorem classify (i : Disjoint A B) (s : #B+1 < #A)
    (b : edges G (A ∪ B) ≤ edges G A + 2) : Pattern G A B ∨ Handle G A B := by
  by_cases p : ∀ x ∈ B, Bounds567.deg G A x ≤ 1
  · exact Or.inl ⟨i,by omega,forest_two i b p⟩
  push Not at p
  obtain ⟨x,a,t⟩ := p
  have q : x ∉ A := fun k => disjoint_left.mp i k a
  have v : insert x A ⊆ A ∪ B := insert_subset (mem_union_right A a) subset_union_left
  have h := edges_mono G v
  rw [add_edges G q] at h
  obtain ⟨y,k,j⟩ := anchor t (by omega)
  refine Or.inr ⟨i,s,x,a,y,k,j,forest_two ?_ ?_ ?_⟩
  · rw [disjoint_insert_left]
    exact ⟨notMem_erase _ _,i.mono_right (erase_subset _ _)⟩
  · rw [insert_union,←union_insert,insert_erase a,add_edges G q]
    omega
  intro z o
  obtain ⟨w,m⟩ := mem_erase.mp o
  by_contra! g
  have e := two_high (mem_union_right A m) (mem_union_right A a) w
    (fun l => disjoint_left.mp i l m) q subset_union_left
    (g.trans_le (Bounds567.deg_mono G v z))
    (t.trans_le (Bounds567.deg_mono G subset_union_left x))
  omega

variable [Fintype V] [DecidableRel G.Adj]

theorem at_most_two (p : 128 ≤ n) (w : #A = n) (u : ∀ x, 0 < G.degree x)
    (b : G.edgeSet.ncard ≤ edges G A + 2) :
    diagonalGraphRamsey G ≤ RamseyGaps.diag n := by
  have h := outside (A := A) (t := 2) b u
  have l : #Aᶜ+1 < #A := by omega
  have z : A ∪ Aᶜ = univ := union_compl A
  have i : edges G (A ∪ Aᶜ) ≤ edges G A + 2 := by
    have e := parts G (A ∪ Aᶜ)
    omega
  rcases classify disjoint_compl_right l i with g|g
  · exact g.diagonal z p w
  exact paired g g w w p z z

theorem small_remainder (p : 128 ≤ n) (c : G.IsNClique n A) (u : ∀ x, 0 < G.degree x)
    (b : G.edgeSet.ncard ≤ n.choose 2+2) :
    diagonalGraphRamsey G = RamseyGaps.diag n := by
  have w : edges G A = n.choose 2 := inside_clique c.isClique c.card_eq
  exact Nat.le_antisymm (at_most_two p c.card_eq u (by rwa [w]))
    (clique_lower (c.card_eq ▸ c.isClique.card_le_cliqueNum))

#print axioms classify
#print axioms at_most_two
#print axioms small_remainder
end Bounds545.Bridge
