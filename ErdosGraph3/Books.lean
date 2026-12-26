import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Erdős 600. Graphs in which every edge belongs to a bounded number of triangles

A page of an edge is a triangle containing both endpoints. For a genuine
edge the number of pages equals the number of common neighbors. This file
connects these conventions and defines the threshold using the extremum
over finite simple graphs.
-/

noncomputable section
namespace Bounds600
open SimpleGraph Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {e : Sym2 V}
    {x y z : V} {t : Finset V} {n r : ℕ}

def edges (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset

def triangles (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact G.cliqueFinset 3

def pages (G : SimpleGraph V) (e : Sym2 V) : Finset (Finset V) := by
  classical
  exact (triangles G).filter fun t => e ∈ t.sym2

def common (G : SimpleGraph V) (x y : V) : Finset V := by
  classical
  exact univ.filter fun z => G.Adj x z ∧ G.Adj y z

@[simp] theorem edge_mem : e ∈ edges G ↔ e ∈ G.edgeSet := by
  classical
  exact mem_edgeFinset

@[simp] theorem triangle_mem : t ∈ triangles G ↔ G.IsNClique 3 t := by
  classical
  exact mem_cliqueFinset_iff

@[simp] theorem page_mem : t ∈ pages G e ↔ G.IsNClique 3 t ∧ e ∈ t.sym2 := by
  classical
  simp [pages]

@[simp] theorem common_mem : z ∈ common G x y ↔ G.Adj x z ∧ G.Adj y z := by
  classical
  simp [common]

theorem edges_eq [DecidableRel G.Adj] : edges G = G.edgeFinset := by ext; simp

theorem triangles_eq [DecidableEq V] [DecidableRel G.Adj] :
    triangles G = G.cliqueFinset 3 := by ext; simp

theorem page_pair : t ∈ pages G s(x,y) ↔ G.IsNClique 3 t ∧ x ∈ t ∧ y ∈ t := by
  simp [mem_sym2_iff,Sym2.mem_iff]

theorem pages_card (h : G.Adj x y) :
    #(pages G s(x,y)) = #(common G x y) := by
  classical
  symm
  apply card_bij (fun z _ => ({x,y,z} : Finset V))
  · intro z hz
    exact page_pair.mpr ⟨is3Clique_triple_iff.mpr ⟨h,common_mem.mp hz⟩,by simp,by simp⟩
  · intro z hz w _ eq
    have a := common_mem.mp hz
    have m : z ∈ ({x,y,w} : Finset V) := eq ▸ (by simp : z ∈ ({x,y,z} : Finset V))
    simpa [a.1.ne',a.2.ne'] using m
  · intro T ht
    obtain ⟨cl,hx,hy⟩ := page_pair.mp ht
    have sub : ({x,y} : Finset V) ⊆ T := by simp [Finset.subset_iff,hx,hy]
    have len : #({x,y} : Finset V) = 2 := by simp [h.ne]
    have small : ({x,y} : Finset V) ⊂ T :=
      ⟨sub,fun rev => by have := card_le_card rev; rw [len,cl.card_eq] at this; omega⟩
    obtain ⟨z,hz',hz⟩ := exists_of_ssubset small
    have ne : z ≠ x ∧ z ≠ y := by simpa using hz
    have eq : ({x,y,z} : Finset V) = T := by
      refine eq_of_subset_of_card_le (by simp [Finset.subset_iff,hx,hy,hz']) ?_
      rw [cl.card_eq]
      simp [h.ne,ne.1.symm,ne.2.symm]
    rw [← eq] at cl
    exact ⟨z,common_mem.mpr (is3Clique_triple_iff.mp cl).2,eq⟩

def Valid (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ e ∈ edges G, 0 < #(pages G e) ∧ #(pages G e) < r

theorem valid_iff : Valid G r ↔
    ∀ ⦃x y⦄, G.Adj x y → 0 < #(common G x y) ∧ #(common G x y) < r := by
  constructor
  · intro h x y adj
    rw [← pages_card adj]
    exact h s(x,y) (by simpa)
  · intro h e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have a : G.Adj x y := by simpa using he
      rw [pages_card a]
      exact h a

theorem from_locally_linear (h : G.LocallyLinear) (hr : 2 ≤ r) : Valid G r := by
  intro e he
  have sub := h.1.mem_sym2_subsingleton (G.not_isDiag_of_mem_edgeSet (edge_mem.mp he))
  have atMost : #(pages G e) ≤ 1 := by
    refine card_le_one.mpr ?_
    intro t ht s hs
    exact sub (page_mem.mp ht) (page_mem.mp hs)
  refine ⟨?_,by omega⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨t,ht⟩ := h.2 (show G.Adj x y by simpa using he)
    exact card_pos.mpr ⟨t,page_pair.mpr ht⟩

end Bounds600
