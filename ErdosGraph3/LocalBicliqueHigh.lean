import ErdosGraph3.LocalBicliqueBase

/-!
# A vertex adjacent to all but at most one other vertex

In a triangle-free graph its neighbours form an independent set.
All edges away from this vertex therefore meet the remaining
vertex, if present. Use the cap on their common neighbourhood.
-/

noncomputable section
namespace Bounds667.Pair
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Square (NoTri)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

lemma last_vertex (u : #S = p+2) (i : x ∈ S) (l : p ≤ deg G S x) :
    ∃ y ∈ S.erase x, ∀ z ∈ (S.erase x).erase y, G.Adj x z := by
  obtain ⟨B,a,b⟩ := exists_subset_card_eq l
  have w : B ⊆ S.erase x := by
    intro z j
    obtain ⟨g,h⟩ := mem_near.mp (a j)
    exact mem_erase.mpr ⟨h.ne.symm,g⟩
  have t : #(S.erase x \ B) = 1 := by
    rw [card_sdiff_of_subset w,card_erase_of_mem i,u,b]
    omega
  obtain ⟨y,j⟩ := card_eq_one.mp t
  have v : y ∈ S.erase x \ B := by rw [j];simp
  refine ⟨y,(mem_sdiff.mp v).1,fun z k => ?_⟩
  have e : z ∈ B := by
    by_contra c
    have f := mem_sdiff.mpr ⟨(mem_erase.mp k).2,c⟩
    rw [j] at f
    exact (mem_erase.mp k).1 (mem_singleton.mp f)
  exact (mem_near.mp (a e)).2

theorem high (h : Cap G p) (g : NoTri G) (a : 2 ≤ p)
    (u : #S = p+2) (i : x ∈ S) (l : p ≤ deg G S x) :
    #(edges G S) < 2*p := by
  obtain ⟨y,j,t⟩ := last_vertex u i l
  have v := remove G i
  have w := remove G j
  rw [no_edges g t,add_zero] at w
  rcases le_or_gt (deg G S x) p with b|b
  · have d : near G (S.erase x) y ⊆ near G S x ∩ near G S y := by
      intro z k
      obtain ⟨r,s⟩ := mem_near.mp k
      have q := (mem_erase.mp r).2
      exact mem_inter.mpr ⟨mem_near.mpr ⟨q,t z (mem_erase.mpr ⟨s.ne.symm,r⟩)⟩,
        mem_near.mpr ⟨q,s⟩⟩
    have f : deg G (S.erase x) y < p :=
      lt_of_le_of_lt (card_le_card d) (h (mem_erase.mp j).1.symm S)
    omega
  have c := deg_add G i
  have f : near Gᶜ S x = ∅ := card_eq_zero.mp (by change deg Gᶜ S x = 0;omega)
  have t' : ∀ z ∈ S.erase x, G.Adj x z := by
    intro z k
    by_contra r
    obtain ⟨s,d⟩ := mem_erase.mp k
    have w : z ∈ near Gᶜ S x := mem_near.mpr ⟨d,s.symm,r⟩
    simp [f] at w
  rw [no_edges g t'] at v
  omega
#print axioms last_vertex
#print axioms high
end Bounds667.Pair
