import ErdosGraph3.InducedCoreFill

/-!
# Unordered edge sets and their even subgraphs

Represent the edges by two-element vertex sets. The parity
condition applies to every vertex, including the contracted root.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

def Pairs (E : Finset (Finset V)) := ∀ e ∈ E, #e = 2

def nodes (E : Finset (Finset V)) := E.biUnion id

def inc (E : Finset (Finset V)) (x : V) := #(E.filter (x ∈ ·))

def Euler (E : Finset (Finset V)) := ∀ x, Even (inc E x)

def Circuit (E : Finset (Finset V)) := E.Nonempty ∧ ∀ x ∈ nodes E, inc E x = 2

lemma Pairs.sub (h : Pairs E) (i : F ⊆ E) : Pairs F := fun _ j => h _ (i j)

lemma Pairs.graph (G : SimpleGraph V) (S : Finset V) : Pairs (edges G S) :=
  fun _ j => two j

lemma mem_nodes : x ∈ nodes F ↔ ∃ e ∈ F, x ∈ e := mem_biUnion

lemma nodes_sub (i : F ⊆ E) : nodes F ⊆ nodes E := by
  intro x l
  obtain ⟨e,a,b⟩ := mem_nodes.mp l
  exact mem_nodes.mpr ⟨e,i a,b⟩

lemma in_nodes (i : e ∈ F) : e ⊆ nodes F := fun _ j => mem_nodes.mpr ⟨e,i,j⟩

lemma graph_nodes (G : SimpleGraph V) (S : Finset V) : nodes (edges G S) ⊆ S := by
  intro x l
  obtain ⟨_,j,h⟩ := mem_nodes.mp l
  exact edge_subset j h

lemma pos : 0 < inc E x ↔ x ∈ nodes E := by
  simp [inc,card_pos,mem_nodes,Finset.Nonempty]

lemma off (u : x ∉ nodes E) : inc E x = 0 := Nat.eq_zero_of_not_pos (mt pos.mp u)

lemma touch (u : e ∈ E) (i : x ∈ e) : 0 < inc E x := pos.mpr (in_nodes u i)

lemma inc_sub (h : F ⊆ E) (x : V) : inc F x ≤ inc E x :=
  card_le_card (filter_subset_filter _ h)

theorem count (h : Pairs E) : ∑ x ∈ nodes E, inc E x = 2*#E := by
  have a := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun x e => x ∈ e) (s:=nodes E) (t:=E)
  have b (e) (u : e ∈ E) : #(bipartiteBelow (fun x e => x ∈ e) (nodes E) e) = 2 := by
    have v : (nodes E).filter (· ∈ e) = e := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp (fun i => in_nodes u i))
    rw [bipartiteBelow,v,h _ u]
  rw [sum_congr rfl b,sum_const,smul_eq_mul,mul_comm] at a
  exact a

#print axioms graph_nodes
#print axioms pos
#print axioms count
end Bounds614.Cycles
