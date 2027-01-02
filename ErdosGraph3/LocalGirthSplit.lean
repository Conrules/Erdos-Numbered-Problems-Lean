import ErdosGraph3.LocalGirthIsolate

/-!
# Splitting off a small isolated set

We may delete an isolated set of size at most d+1 when
proving the upper bound d on average degree.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

lemma Isolated.edges_le (a : Isolated G S T) :
    #(edges G S) ≤ #(edges G T) + #(edges G (S \ T)) := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro E h
  obtain ⟨x,i,y,j,e,rfl⟩ := edge_rep h
  by_cases k : x ∈ T
  · exact mem_union_left _ (to_pair k (a k j e) e)
  have b : y ∉ T := fun u => k (a u i e.symm)
  exact mem_union_right _ (to_pair (mem_sdiff.mpr ⟨i,k⟩) (mem_sdiff.mpr ⟨j,b⟩) e)

lemma trivial_cap (G : SimpleGraph V) (t : #T ≤ d+1) :
    2 * #(edges G T) ≤ #T * d := by
  rw [← handshake,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun x i => ?_
  have a : near G T x ⊆ T.erase x := by
    intro y j
    obtain ⟨u,e⟩ := mem_near.mp j
    exact mem_erase.mpr ⟨e.ne.symm,u⟩
  rw [deg]
  exact (card_le_card a).trans (by rw [card_erase_of_mem i];omega)

theorem Isolated.reduce (a : Isolated G S T) (i : T ⊆ S) (j : #T ≤ d+1)
    (u : 2 * #(edges G (S \ T)) ≤ #(S \ T) * d) : 2 * #(edges G S) ≤ #S*d := by
  have t := Nat.mul_le_mul_right d (card_sdiff_add_card_eq_card i).le
  rw [add_mul] at t
  have b := trivial_cap G j
  have f := a.edges_le
  omega
#print axioms Isolated.edges_le
#print axioms trivial_cap
#print axioms Isolated.reduce
end Bounds667.Growth
