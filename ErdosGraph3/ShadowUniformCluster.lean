import ErdosGraph3.ShadowUniformBase

/-!
# The cluster of a conflicting edge has at most three members

Beyond the centre, each conflicting edge adds at most h
vertices. Three such additions would already violate
the spanning condition.
-/

noncomputable section
namespace Bounds1178.Blocks
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)} {h n : ℕ}
  {e f g j D : Finset V} {i x y z u v w : V} {ε : ℝ}

def cluster (H : Finset (Finset V)) (h : ℕ) (e : Finset V) :=
  H.filter fun f => #(e ∪ f) ≤ 2*h+2

lemma mem_cluster : f ∈ cluster H h e ↔ f ∈ H ∧ #(e ∪ f) ≤ 2*h+2 := mem_filter

lemma center (a : Free H h) (p : e ∈ H) : e ∈ cluster H h e :=
  mem_cluster.mpr ⟨p,by rw [union_idempotent,a.size p]; omega⟩

lemma add_one (a : Free H h) (p : e ∈ H) (d : e ⊆ D) (q : f ∈ cluster H h e) :
    #(D ∪ f) ≤ #D + h := by
  have r := card_union_add_card_inter D (e ∪ f)
  have m := card_le_card (show e ⊆ D ∩ (e ∪ f) from subset_inter d subset_union_left)
  rw [a.size p] at m
  rw [← union_assoc,union_eq_left.mpr d] at r
  have := (mem_cluster.mp q).2
  omega

lemma small (a : Free H h) (p : e ∈ H) : #(cluster H h e) ≤ 3 := by
  by_contra! t
  have m := card_erase_add_one (center a p)
  obtain ⟨f,g,j,x,y,z,b,c,d⟩ := two_lt_card_iff.mp
    (show 2 < #((cluster H h e).erase e) by omega)
  obtain ⟨ef,q⟩ := mem_erase.mp x
  obtain ⟨eg,r⟩ := mem_erase.mp y
  obtain ⟨ej,s⟩ := mem_erase.mp z
  have v := a.wide p (mem_cluster.mp q).1 (mem_cluster.mp r).1 (mem_cluster.mp s).1
    ⟨ef.symm,eg.symm,ej.symm,b,c,d⟩
  rw [← union_assoc] at v
  have u := add_one a p (show e ⊆ e ∪ f from subset_union_left) r
  have w := add_one a p (show e ⊆ e ∪ f ∪ g from subset_union_left.trans subset_union_left) s
  have := (mem_cluster.mp q).2
  omega

#print axioms add_one
#print axioms small
end Bounds1178.Blocks
