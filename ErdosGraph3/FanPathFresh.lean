import ErdosGraph3.FanPathTrim

/-!
# Choosing two new vertices over an edge

For each forbidden vertex w of low codegree with x,
remove the fewer than t common neighbours from the first
choice. Then w cannot occur as the second choice. The
remaining exceptional forbidden vertices are dealt with
by using extra codegree for the chosen pair.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y z u v w a b c d i j : V} {t q : ℕ} {S R : Finset V}

def smallSet (G : SimpleGraph V) (t : ℕ) (x w : V) : Finset V :=
  if #(joint G x w) < t then joint G x w else ∅

lemma smallSet_card (G : SimpleGraph V) (t : ℕ) (x w : V) :
    #(smallSet G t x w) ≤ t := by
  unfold smallSet
  split
  · omega
  simp

lemma bad_union (G : SimpleGraph V) (t : ℕ) (x : V) (h : #S ≤ 8) :
    #(S ∪ S.biUnion (smallSet G t x)) ≤ 8 + 8*t := by
  refine (card_union_le _ _).trans (Nat.add_le_add h (card_biUnion_le.trans ?_))
  have l := sum_le_sum (s := S) fun w _ => smallSet_card G t x w
  rw [sum_const,smul_eq_mul] at l
  exact l.trans (Nat.mul_le_mul_right _ h)

lemma fresh_many (tid : Tidy G t) (big : 10*t < #(row G q x y))
    (few : #S ≤ 8) (room : #R+2 ≤ q)
    (good : ∀ w ∈ S, w ≠ x → G.Adj y w → w ∉ R → #(joint G x w) < t) :
    Fresh G x y S := by
  have b := bad_union G t x few
  have ht := tid.large
  obtain ⟨a,p,r⟩ := exists_mem_notMem_of_card_lt_card
    (b.trans_lt (show 8+8*t < #(row G q x y) by omega))
  obtain ⟨xa,_,many⟩ := mem_row.mp p
  obtain ⟨v,pv,nv⟩ := exists_mem_notMem_of_card_lt_card
    ((card_insert_le x R).trans_lt (by omega : #R+1 < #(joint G y a)))
  obtain ⟨yv,av⟩ := mem_joint.mp pv
  obtain ⟨vx,vr⟩ := not_or.mp (mt mem_insert.mpr nv)
  refine ⟨a,v,xa,yv,av,fun i => r (mem_union_left _ i),?_⟩
  intro vs
  apply r
  apply mem_union_right
  apply mem_biUnion.mpr
  refine ⟨v,vs,?_⟩
  rw [smallSet,if_pos (good v vs vx yv vr)]
  exact mem_joint.mpr ⟨xa,av.symm⟩

lemma fresh_unmarked (tid : Tidy G t) (big : 10*t < #(row G 2 x y))
    (few : #S ≤ 8) (unmarked : ¬(row G t y x).Nonempty) :
    Fresh G x y S := by
  apply fresh_many tid big few (R := ∅) (by simp)
  intro w _ wx yw _
  exact lt_of_not_ge fun hi => unmarked ⟨w,mem_row.mpr ⟨yw,wx.symm,hi⟩⟩

lemma big_at {n : ℕ} (h : n ≤ #(joint G y z)) (xz : G.Adj x z) (yz : y ≠ z)
    (ok : z ∈ row G n x y → 10*t < #(row G n x y)) : 10*t < #(row G n x y) :=
  ok (mem_row.mpr ⟨xz,yz,h⟩)

#print axioms fresh_many
#print axioms fresh_unmarked
end Bounds766.Fan
