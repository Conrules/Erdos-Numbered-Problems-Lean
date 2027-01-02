import ErdosGraph3.LocalSphereDisk

/-!
# Joining vertices to the centre while avoiding the last point

The invariant is one fewer edge than vertices or better.
Joining a vertex at distance at most i costs at most i new
vertices. A prescribed point on the outer layer can be kept out.
-/

noncomputable section
namespace Bounds667.Sphere
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Growth (Floor increase)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u v w : V} {n N m k p q r t a b d i j h K : ℕ}

def Enough (G : SimpleGraph V) (A : Finset V) : Prop := #A ≤ #(edges G A) + 1

lemma Enough.extend (a : Enough G A) (j : y ∈ A) (e : G.Adj z y) : Enough G (insert z A) := by
  by_cases u : z ∈ A
  · rwa [insert_eq_of_mem u]
  have t := increase j u e
  unfold Enough at *
  rw [card_insert_of_notMem u]
  omega

lemma single (G : SimpleGraph V) (x : V) : Enough G {x} :=
  (card_singleton x).le.trans (Nat.le_add_left _ _)

theorem join (v : y ∈ disk G S x i) (a : Enough G A) (u : x ∈ A) :
    ∃ T, A ⊆ T ∧ T ⊆ A ∪ disk G S x i ∧ y ∈ T ∧ Enough G T ∧ #T ≤ #A+i := by
  induction i generalizing y with
  | zero =>
    rw [disk,mem_singleton] at v
    exact ⟨A,Subset.rfl,subset_union_left,v.symm ▸ u,a,le_rfl⟩
  | succ i ih =>
    rcases step.mp v with v|⟨m,z,t,e⟩
    · obtain ⟨T,b,c,d,f,g⟩ := ih v
      exact ⟨T,b,c.trans (union_subset_union_right old),d,f,by omega⟩
    obtain ⟨T,b,c,d,f,g⟩ := ih t
    refine ⟨insert y T,b.trans (subset_insert _ _),?_,mem_insert_self _ _,
      f.extend d e,(card_insert_le ..).trans (by omega)⟩
    apply insert_subset
    · exact mem_union_right _ (step.mpr (.inr ⟨m,z,t,e⟩))
    exact c.trans (union_subset_union_right old)

theorem avoid (v : y ∈ disk G S x (i+1)) (n : y ≠ z) (b : z ∉ disk G S x i)
    (a : Enough G A) (u : x ∈ A) (l : z ∉ A) :
    ∃ T, A ⊆ T ∧ T ⊆ A ∪ disk G S x (i+1) ∧ y ∈ T ∧ z ∉ T ∧ Enough G T ∧ #T ≤ #A+(i+1) := by
  rcases step.mp v with v|⟨m,w,t,e⟩
  · obtain ⟨T,c,d,f,g,h⟩ := join v a u
    exact ⟨T,c,d.trans (union_subset_union_right old),f,
      fun p => (mem_union.mp (d p)).elim l b,g,by omega⟩
  obtain ⟨T,c,d,f,g,h⟩ := join t a u
  refine ⟨insert y T,c.trans (subset_insert _ _),?_,mem_insert_self _ _,?_,
    g.extend f e,(card_insert_le ..).trans (by omega)⟩
  · exact insert_subset (mem_union_right _ (step.mpr (.inr ⟨m,w,t,e⟩)))
      (d.trans (union_subset_union_right old))
  intro p
  exact (mem_insert.mp p).elim n.symm fun q => (mem_union.mp (d q)).elim l b

#print axioms Enough.extend
#print axioms join
#print axioms avoid
end Bounds667.Sphere
