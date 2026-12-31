import ErdosGraph3.ShadowTrimGeneral
import Mathlib.Data.Finset.Max

/-!
# Tight extensions away from a maximal dense family

At each edge e fix a largest subfamily B containing e
on at most k edges and h|B|+2 vertices. Starting from B,
a larger family of size at most k on h|F|+3 or fewer
vertices has exact equality and fewer than k edges.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

abbrev points (S : Finset (Finset V)) := S.biUnion id

lemma more (a : E ⊆ S) : points E ⊆ points S := by
  intro x m
  obtain ⟨f,p,q⟩ := mem_biUnion.mp m
  exact Trim.in_union (a p) q

lemma extend : points (insert e S) = points S ∪ e := by
  rw [points,biUnion_insert,id_eq,union_comm]

def Dense (h k : ℕ) (e : Finset V) (F : Finset (Finset V)) :=
  e ∈ F ∧ #F ≤ k ∧ #(points F) ≤ #F*h+2

structure Core (H : Finset (Finset V)) (h k : ℕ) (e : Finset V)
    (B : Finset (Finset V)) : Prop where
  sub : B ⊆ H
  hit : e ∈ B
  few : #B < k
  size : #(points B) ≤ #B*h+2
  top : ∀ ⦃F : Finset (Finset V)⦄, F ⊆ H → Dense h k e F → #F ≤ #B

lemma core_exists (a : Sparse H h k) (p : 2 ≤ k) (m : e ∈ H) :
    ∃ B, Core H h k e B := by
  let Z := H.powerset.filter (Dense h k e)
  have t : ({e} : Finset (Finset V)) ∈ Z := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr m),?_⟩
    simp [Dense,points,a.shape.size m,show 1 ≤ k by omega]
  obtain ⟨B,b,w⟩ := exists_max_image Z card ⟨_,t⟩
  obtain ⟨d,i,j,s⟩ := mem_filter.mp b
  have v := mem_powerset.mp d
  refine ⟨B,v,i,?_,s,fun F r z => w F (mem_filter.mpr ⟨mem_powerset.mpr r,z⟩)⟩
  by_contra! y
  have q := le_antisymm j y
  rw [q] at s
  exact (not_lt.mpr (le_trans s (by omega))) (a.wide v q)

lemma Core.limit (c : Core H h k e B) (a : Sparse H h k) (i : F ⊆ H)
    (s : e ∈ F) (v : #B < #F) (w : #F ≤ k) (q : #(points F) ≤ #F*h+3) :
    #F < k ∧ #(points F) = #F*h+3 := by
  constructor
  · by_contra! m
    have b := le_antisymm w m
    rw [b] at q
    exact (not_lt.mpr q) (a.wide i b)
  · exact le_antisymm q (by
      by_contra! r
      exact v.not_ge (c.top i ⟨s,w,by omega⟩))

#print axioms core_exists
#print axioms Core.limit
end Bounds1178.Angles
