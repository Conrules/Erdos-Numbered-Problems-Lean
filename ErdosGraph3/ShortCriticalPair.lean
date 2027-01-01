import ErdosGraph3.ChromaStableExtract

/-!
# Small critical sets and nonedges

This section connects the critical core argument for
Erdős 87 to the edge budget in Erdős 545. A set of
at most k+2 vertices which is not k-colourable must
contain a clique of order k+1.
-/

noncomputable section
namespace Bounds87.Short
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T U D A B : Finset V}
  {x y z : V} {k n t r s a b d : ℕ}

lemma full (h : ¬ Paint G S k) (w : #S ≤ k+1) : G.IsClique (S : Set V) := by
  obtain ⟨c,f,T,i,a,e⟩ := pairs G S
  have r : k < c := lt_of_not_ge (fun t => h (Stable.monotone f Subset.rfl t))
  have v : T = S := eq_of_subset_of_card_le i (by omega)
  rwa [←v]

lemma join_pair (h : Critical G S k) (w : #S = k+2)
    (i : x ∈ S) (j : y ∈ S) (a : x ≠ y) (q : ¬ G.Adj x y) :
    ∃ T ⊆ S, G.IsNClique (k+1) T := by
  let B : Finset V := {x,y}
  let T := S \ B
  have p : B ⊆ S := insert_subset i (singleton_subset_iff.mpr j)
  have r : #T = k := by
    have f := card_sdiff_add_card_eq_card p
    rw [show #B = 2 from card_pair a,w] at f
    unfold T;omega
  have m : Gᶜ.IsClique (B : Set V) := by
    rw [show B = {x,y} from rfl,coe_insert,coe_singleton,isClique_pair]
    exact fun z => ⟨z,q⟩
  obtain ⟨c,f,U,l,b,u⟩ := pairs G T
  have v : k ≤ c := by
    by_contra! z
    exact h.1 (Stable.monotone (fresh (S := S) (T := B) f m) Subset.rfl z)
  have e : U = T := eq_of_subset_of_card_le l (by omega)
  subst U
  have g : S.filter (G.Adj x) ⊆ T := by
    intro t z
    obtain ⟨o,d⟩ := mem_filter.mp z
    exact mem_sdiff.mpr ⟨o,by simp [B,d.ne',show t ≠ y from fun r => q (r ▸ d)]⟩
  have j' := eq_of_subset_of_card_le g (r.le.trans (h.degree i))
  refine ⟨insert x T,insert_subset i sdiff_subset,?_,?_⟩
  · rw [coe_insert]
    exact b.insert fun t z _ => (mem_filter.mp (show t ∈ S.filter (G.Adj x) by
      rw [j'];exact z)).2
  rw [card_insert_of_notMem (by simp [T,B]),r]

theorem short (h : ¬ Paint G S k) (w : #S ≤ k+2) :
    ∃ T ⊆ S, G.IsNClique (k+1) T := by
  obtain ⟨D,l,u⟩ := Stable.critical_subset h
  have d := (card_le_card l).trans w
  have y := u.long
  by_cases a : G.IsClique (D : Set V)
  · obtain ⟨T,i,b⟩ := exists_subset_card_eq (show k+1 ≤ #D from y)
    exact ⟨T,i.trans l,fun _ r _ s => a (i r) (i s),b⟩
  obtain ⟨x,z,g,f⟩ := G.not_isClique_iff.mp a
  have e : #D = k+2 := by
    by_contra! b
    exact a (full u.1 (by omega))
  obtain ⟨T,i,b⟩ := join_pair u e x.property z.property (fun k => g (Subtype.ext k)) f
  exact ⟨T,i.trans l,b⟩

#print axioms full
#print axioms join_pair
#print axioms short
end Bounds87.Short
