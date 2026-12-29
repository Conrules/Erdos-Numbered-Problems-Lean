import ErdosGraph3.PiecesArrow

/-!
# Attaching an arbitrary piece along a small vertex boundary

Each earlier vertex touching the new piece forbids at most
d sites, independently of the number of incident edges.
Every earlier vertex also costs its own site for injectivity.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {U V W : Type*} {P : SimpleGraph U} {R : SimpleGraph V} {H : SimpleGraph W}
  {S T A B : Finset W} {Y Z : Finset V} {C : Finset U}
  {a b c d i j k m n : ℕ}

variable {cost : Finset W → ℕ}

def rim (H : SimpleGraph W) (S B : Finset W) :=
  (S \ B).filter (fun x => ∃ y ∈ B, H.Adj x y)

lemma attach_piece (s : S ⊆ A) (b : B ⊆ S) (ne : B.Nonempty)
    (h : Supply H R A cost) (prior : Fits H R (S \ B) Y)
    (red : ∀ v ∈ Y, deg R Y v ≤ d)
    (size : #(S \ B) + #(rim H S B)*d + cost B ≤ #Y) : Fits H R S Y := by
  obtain ⟨f,fi,fm,fb⟩ := prior
  let used := (S \ B).image f
  let Z := (rim H S B).biUnion (fun x => near R Y (f x))
  have charge : #(used ∪ Z) ≤ #(S \ B) + #(rim H S B)*d := by
    refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _x ∈ rim H S B, d := sum_le_sum fun x hx =>
        red _ (fm _ (mem_filter.mp hx).1)
      _ = _ := by rw [sum_const,smul_eq_mul]
  have c : cost B ≤ #(Y \ (used ∪ Z)) := by
    have v : Y ⊆ (used ∪ Z) ∪ (Y \ (used ∪ Z)) := by
      intro x hx
      by_cases z : x ∈ used ∪ Z
      · exact mem_union_left _ z
      exact mem_union_right _ (mem_sdiff.mpr ⟨hx,z⟩)
    have y := (card_le_card v).trans (card_union_le _ _)
    omega
  obtain ⟨g,gi,gm,gb⟩ := h _ (b.trans s) ne _ c
  have diff {x y} (hx : x ∈ B) (hy : y ∈ S \ B) : g x ≠ f y :=
    fun e => (mem_sdiff.mp (gm x hx)).2
      (mem_union_left _ (e.symm ▸ mem_image_of_mem f hy))
  have across {x y} (hx : x ∈ B) (hy : y ∈ S \ B) (a : H.Adj x y) :
      ¬ R.Adj (g x) (f y) := by
    intro r
    have p : y ∈ rim H S B := mem_filter.mpr ⟨hy,x,hx,a.symm⟩
    obtain ⟨u,v⟩ := mem_sdiff.mp (gm x hx)
    exact v (mem_union_right _ (mem_biUnion.mpr ⟨y,p,mem_near.mpr ⟨u,r.symm⟩⟩))
  let f' (x : W) := if x ∈ B then g x else f x
  refine ⟨f',?_,?_,?_⟩
  · intro x hx y hy e
    unfold f' at e
    split_ifs at e with t v v
    · exact gi t v e
    · exact (diff t (mem_sdiff.mpr ⟨hy,v⟩) e).elim
    · exact (diff v (mem_sdiff.mpr ⟨hx,t⟩) e.symm).elim
    exact fi (mem_sdiff.mpr ⟨hx,t⟩) (mem_sdiff.mpr ⟨hy,v⟩) e
  · intro x hx
    unfold f'
    split
    · exact (mem_sdiff.mp (gm x ‹_›)).1
    exact fm x (mem_sdiff.mpr ⟨hx,‹_›⟩)
  intro x hx y hy a
  unfold f'
  split_ifs with t v v
  · exact gb x t y v a
  · exact across t (mem_sdiff.mpr ⟨hy,v⟩) a
  · exact fun e => across v (mem_sdiff.mpr ⟨hx,t⟩) a.symm e.symm
  exact fb x (mem_sdiff.mpr ⟨hx,t⟩) y (mem_sdiff.mpr ⟨hy,v⟩) a

#print axioms attach_piece
end Bounds568
