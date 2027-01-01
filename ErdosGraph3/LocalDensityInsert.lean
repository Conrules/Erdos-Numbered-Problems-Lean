import ErdosGraph3.LocalDensityStars

/-!
# Deletion and addition of one vertex

A new vertex adjacent to every vertex of S adds exactly |S|
edges. This will turn local edge caps into degree restrictions.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

open Bounds544.Shearer (deg)

lemma delete (G : SimpleGraph V) (S : Finset V) (x : V) :
    (edges G S).filter (x ∉ ·) = edges G (S.erase x) := by
  ext E
  rw [mem_filter,mem_edges,mem_edges,mem_powersetCard,mem_powersetCard]
  have a : E ⊆ S.erase x ↔ E ⊆ S ∧ x ∉ E := by
    constructor
    · exact fun t => ⟨t.trans (erase_subset _ _),fun i => notMem_erase _ _ (t i)⟩
    exact fun ⟨t,i⟩ y j => mem_erase.mpr ⟨fun h => i (h ▸ j),t j⟩
  rw [a]
  tauto

lemma remove (G : SimpleGraph V) (i : x ∈ S) :
    deg G S x + #(edges G (S.erase x)) = #(edges G S) := by
  rw [← star_card G i,← delete,card_filter_add_card_filter_not]

lemma add_tip (G : SimpleGraph V) (a : ∀ y ∈ S, G.Adj x y) :
    #(edges G (insert x S)) = #S + #(edges G S) := by
  have b : x ∉ S := fun i => G.irrefl (a x i)
  have t := remove G (mem_insert_self x S)
  have h : near G (insert x S) x = S := by
    ext y
    rw [mem_near,mem_insert]
    exact ⟨fun u => u.1.resolve_left u.2.ne.symm,fun i => ⟨Or.inr i,a y i⟩⟩
  rwa [deg,h,erase_insert b,eq_comm] at t

lemma disjoint_tip (a : ∀ y ∈ S, G.Adj x y) : x ∉ S := fun i => G.irrefl (a x i)
#print axioms delete
#print axioms remove
#print axioms add_tip
end Bounds667
