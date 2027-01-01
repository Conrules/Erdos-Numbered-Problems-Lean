import ErdosGraph3.TriangleChoicesHalving

/-!
# The bits queried by a single edge

Use one coordinate for each triangle. Every edge queries at most
d bits if each edge belongs to at most d triangles.
-/

noncomputable section
namespace Bounds667.Choices
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds159.Weight (Book)

lemma three_points (a : x ≠ y) (s : ({x,y} : Finset V) ⊆ T) (v : #T = 3) :
    ∃ z ∈ T, z ≠ x ∧ z ≠ y ∧ {x,y,z} = T := by
  have h : #(T \ {x,y}) = 1 := by rw [card_sdiff_of_subset s,card_pair a,v]
  obtain ⟨z,e⟩ := card_eq_one.mp h
  have i : z ∈ T \ {x,y} := by simp [e]
  obtain ⟨t,c⟩ := mem_sdiff.mp i
  simp only [mem_insert,mem_singleton,not_or] at c
  refine ⟨z,t,c.1,c.2,?_⟩
  have b := sdiff_union_of_subset s
  rw [e] at b
  rw [← b]
  ext u
  simp;tauto

variable [Fintype V]

def support (G : SimpleGraph V) (E : Finset V) :=
  univ.filter fun T : Finset V => #T = 3 ∧ G.IsClique (T : Set V) ∧ E ⊆ T

lemma mem_support :
    T ∈ support G E ↔ #T = 3 ∧ G.IsClique (T : Set V) ∧ E ⊆ T := by
  simp only [support,mem_filter,mem_univ,true_and]

theorem width (h : Book G univ (d+1)) (i : E ∈ edges G univ) :
    #(support G E) ≤ d := by
  obtain ⟨x,a,y,b,e,rfl⟩ := edge_rep i
  have v : support G {x,y} ⊆ (near G univ x ∩ near G univ y).image
      (fun z => ({x,y,z} : Finset V)) := by
    intro T j
    obtain ⟨u,l,s⟩ := mem_support.mp j
    obtain ⟨z,g,k,m,r⟩ := three_points e.ne s u
    exact mem_image.mpr ⟨z,mem_inter.mpr
      ⟨mem_near.mpr ⟨mem_univ _,l (s (by simp)) g k.symm⟩,
       mem_near.mpr ⟨mem_univ _,l (s (by simp)) g m.symm⟩⟩,r⟩
  exact (card_le_card v).trans (card_image_le.trans (Nat.le_of_lt_succ (h a b e)))
#print axioms three_points
#print axioms width
end Bounds667.Choices
