import ErdosGraph3.LocalDensityUpper

/-!
# Stars and induced degree sums

All degrees and edges in the handshake identity are relative
to the specified finite vertex set.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

open Bounds544.Shearer (deg)

lemma star (G : SimpleGraph V) (i : x ∈ S) :
    (edges G S).filter (x ∈ ·) = (near G S x).image (fun y => ({x,y} : Finset V)) := by
  ext E
  constructor
  · intro j
    obtain ⟨u,v⟩ := mem_filter.mp j
    obtain ⟨a,s,b,t,e,rfl⟩ := edge_rep u
    simp only [mem_insert,mem_singleton] at v
    rcases v with rfl|rfl
    · exact mem_image.mpr ⟨b,mem_near.mpr ⟨t,e⟩,rfl⟩
    exact mem_image.mpr ⟨a,mem_near.mpr ⟨s,e.symm⟩,pair_comm _ _⟩
  intro j
  obtain ⟨y,u,rfl⟩ := mem_image.mp j
  obtain ⟨a,b⟩ := mem_near.mp u
  exact mem_filter.mpr ⟨to_pair i a b,mem_insert_self _ _⟩

lemma star_card (G : SimpleGraph V) (i : x ∈ S) :
    #((edges G S).filter (x ∈ ·)) = deg G S x := by
  rw [star G i,card_image_of_injOn]
  intro y j z _ h
  have a := (mem_near.mp j).2.ne.symm
  change ({x,y} : Finset V) = {x,z} at h
  have b : y ∈ ({x,z} : Finset V) := by rw [← h];simp
  simpa [a] using b

theorem handshake (G : SimpleGraph V) (S : Finset V) :
    ∑ x ∈ S, deg G S x = 2*#(edges G S) := by
  have a := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun x E => x ∈ E) (s := S) (t := edges G S)
  unfold bipartiteAbove at a
  have b (E) (j : E ∈ edges G S) :
      #(bipartiteBelow (fun x E => x ∈ E) S E) = 2 := by
    have w : S.filter (· ∈ E) = E := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp (fun h => edge_subset j h))
    rw [bipartiteBelow,w,two j]
  rw [sum_congr rfl (fun x i => (star_card G i).symm),a,
    sum_congr rfl b,sum_const,smul_eq_mul,mul_comm]
#print axioms star_card
#print axioms handshake
end Bounds667
