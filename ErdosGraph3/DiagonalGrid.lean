import ErdosGraph3.DiagonalGaps

/-!
# Aligning the missing pairs

Number the three missing pairs simultaneously in the two
parts. Use index zero on both sides for the remaining full
row and full column.
-/

noncomputable section
namespace Bounds766.Diagonal
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown
open Bounds766.Growth Bounds766.Sampling
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {A B U W : Finset V} {a b c d x y : V}
  {n m k p : ℕ}
structure Grid (G : SimpleGraph V) (u v : Fin 4 ↪ V) : Prop where
  separate : ∀ i j, u i ≠ v j
  off : ∀ i j, i ≠ j → G.Adj (u i) (v j)
  on : G.Adj (u 0) (v 0)

variable [Fintype V]

theorem layout (p : G.IsBipartite) (g : No33 G)
    (e : G.edgeSet.ncard = 13) (size : Fintype.card V = 8) :
    ∃ u v, Grid G u v := by
  obtain ⟨A,B,s,r,c⟩ := balanced p g e size
  let t := (Finset.equivFinOfCardEq (gap_size s e r c)).symm
  let f (i : Fin 3) := (t i).val
  have w (i) : f i ∈ gaps G A B := (t i).property
  have a : Function.Injective (fun i => (f i).1) := by
    intro i j h
    exact t.injective (Subtype.ext (gap_inj s g e r c (w i) (w j) h))
  have b : Function.Injective (fun i => (f i).2) := by
    intro i j h
    have m := gap_inj s.symm g e c r (gap_flip (w i)) (gap_flip (w j)) h
    exact t.injective (Subtype.ext (congrArg Prod.swap m))
  obtain ⟨u,x,j⟩ := complete_list r _ a (fun i => (gap_iff.mp (w i)).1)
  obtain ⟨v,y,k⟩ := complete_list c _ b (fun i => (gap_iff.mp (w i)).2.1)
  have z (i l : Fin 4) (h : ¬G.Adj (u i) (v l)) : i = l ∧ i ≠ 0 := by
    have d : (u i,v l) ∈ gaps G A B := gap_iff.mpr ⟨x i,y l,h⟩
    obtain ⟨q,m⟩ := t.surjective ⟨_,d⟩
    have a : f q = (u i,v l) := congrArg Subtype.val m
    have b : q.succ = i := u.injective ((j q).trans (congrArg Prod.fst a))
    have c : q.succ = l := v.injective ((k q).trans (congrArg Prod.snd a))
    exact ⟨b.symm.trans c,b ▸ Fin.succ_ne_zero q⟩
  refine ⟨u,v,fun i l h => ?_,fun i l h => by_contra fun a => h (z i l a).1,
    by_contra fun a => (z 0 0 a).2 rfl⟩
  exact Set.disjoint_left.mp s.disjoint (x i) (h.symm ▸ y l)

#print axioms layout
end Bounds766.Diagonal
