import ErdosGraph3.ShadowManyPairs

/-!
# At most k−3 covered pairs between distinct link blocks

If k−2 pairs were covered, take their k−2 distinct witnesses.
Their vertices outside the first two edges would number at
most (k−2)h. This gives k edges spanning at most kh+3 points.
-/

noncomputable section
namespace Bounds1178.Many
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks
open scoped Classical

variable {V : Type} {H E F : Finset (Finset V)} {h k κ n r : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {ε δ : ℝ}

theorem cross_limit (a : Sparse H h (κ+3)) (k : Linear H h) (s : Fork H i e f) :
    #(crossPairs H i e f) ≤ κ := by
  by_contra! m
  obtain ⟨P,t,c⟩ := exists_subset_card_eq (show κ+1 ≤ #(crossPairs H i e f) from m)
  let E := P.image (pick H)
  have r : #E = κ+1 := (card_image_of_injOn
    (fun _ b _ d => injective s a.shape k (t b) (t d))).trans c
  have q (g : Finset V) (b : g ∈ E) :
      g ∈ H ∧ g ≠ e ∧ g ≠ f ∧ #(e ∪ f ∪ g) ≤ #(e ∪ f) + h := by
    obtain ⟨p,u,rfl⟩ := mem_image.mp b
    obtain ⟨l,w,_,_,d,y,b1,b2⟩ := data (t u)
    obtain ⟨ne,nf⟩ := apart s a.shape k (t u)
    exact ⟨y,ne,nf,grows a.shape y b1 b2 (mem_union_left _ l) (mem_union_right _ w) d⟩
  have sub : E ⊆ H := fun g b => (q g b).1
  have d1 : e ∉ E := fun b => (q e b).2.1 rfl
  have d2 : f ∉ E := fun b => (q f b).2.2.1 rfl
  have l : #(insert e (insert f E)) = κ+3 := by
    rw [card_insert_of_notMem (by simp [s.ne,d1]),card_insert_of_notMem d2,r]
  have v := a.wide (insert_subset s.left (insert_subset s.right sub)) l
  have z := extend_many (D := e ∪ f) (F := E) fun g b => (q g b).2.2.2
  rw [biUnion_insert,biUnion_insert,id_eq,id_eq,← union_assoc] at v
  rw [r] at z
  have y := s.size a.shape
  linarith only [v,z,y]

lemma weight_limit (a : Sparse H h (κ+3)) (k : Linear H h) (s : Fork H i e f) :
    weight (graph H).Adj (e.erase i) (f.erase i) ≤ κ := by
  exact Nat.cast_le.mpr (cross_limit a k s)

#print axioms cross_limit
#print axioms weight_limit
end Bounds1178.Many
