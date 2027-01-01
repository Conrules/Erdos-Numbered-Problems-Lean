import ErdosGraph3.ChromaStableStrip
import ErdosGraph3.ChromaStableHall

/-!
# Extending a colouring across a sparse cut

Keep all colours on the old side. The choices for the
added vertices must be distinct and must avoid colours
used by their neighbours on the old side.
-/

noncomputable section
namespace Bounds87.Stable
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B U X Y J : Finset V}
  {x y : V} {k p n m t c d D r b a i j q z M h : ℕ}

def choices (G : SimpleGraph V) (T : Finset V) (p : ℕ) (f : V → ℕ) (x : V) :=
  range p \ (T.filter (G.Adj x)).image f

lemma row (q : Cross G X T b) (i : x ∈ X) (p : ℕ) (f : V → ℕ) :
    p ≤ #(choices G T p f x) + b := by
  have l : #(range p) ≤ #(choices G T p f x) + #((T.filter (G.Adj x)).image f) :=
    card_le_card_sdiff_add_card
  rw [card_range] at l
  exact l.trans (Nat.add_le_add_left (card_image_le.trans (q _ i)) _)

lemma columns (g : Cross G T X b) (u : Limited Gᶜ T r) {f : V → ℕ}
    (v : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → f x ≠ f y) (j : ℕ) (l : j < p) :
    #(X.filter fun x => j ∉ choices G T p f x) ≤ r*b := by
  let J := T.filter fun x => f x = j
  have a : J ⊆ T := filter_subset _ _
  have c : Gᶜ.IsClique (J : Set V) := fun x i y k d =>
    ⟨d,fun e => v x (a i) y (a k) e ((mem_filter.mp i).2.trans (mem_filter.mp k).2.symm)⟩
  refine (card_le_card ?_).trans ((g.many a).trans (Nat.mul_le_mul_right _ (u a c)))
  intro x i
  obtain ⟨w,h⟩ := mem_filter.mp i
  have t : j ∈ (T.filter (G.Adj x)).image f :=
    Classical.byContradiction fun z => h (mem_sdiff.mpr ⟨mem_range.mpr l,z⟩)
  obtain ⟨y,m,e⟩ := mem_image.mp t
  exact mem_touched.mpr ⟨y,mem_filter.mpr ⟨(mem_filter.mp m).1,e⟩,w,(mem_filter.mp m).2.symm⟩

theorem add_block (l : Cross G X (S \ X) b) (q : Cross G (S \ X) X b)
    (u : Limited Gᶜ (S \ X) r) (s : #X ≤ p) (w : (r+1)*b ≤ p)
    (a : Paint G (S \ X) p) : Paint G S p := by
  obtain ⟨f,i,g⟩ := a
  rw [add_mul,one_mul] at w
  obtain ⟨e,h,d⟩ := allocate _ (fun _ j => row l j p f) (columns q u g) s w
  have z (x : V) (j : x ∈ X) (y : V) (v : y ∈ S \ X) (t : G.Adj x y) :
      e x ≠ f y := fun r => (mem_sdiff.mp (h x j)).2
        (mem_image.mpr ⟨y,mem_filter.mpr ⟨v,t⟩,r.symm⟩)
  refine ⟨fun x => if x ∈ X then e x else f x,?_,?_⟩
  · intro x r
    by_cases j : x ∈ X
    · simpa only [if_pos j] using mem_range.mp (mem_sdiff.mp (h x j)).1
    simpa only [if_neg j] using i x (mem_sdiff.mpr ⟨r,j⟩)
  intro x r y v t
  by_cases j : x ∈ X <;> by_cases m : y ∈ X
  · simpa only [if_pos j,if_pos m] using (show e x ≠ e y from fun a => t.ne (d j m a))
  · simpa only [if_pos j,if_neg m] using z _ j _ (mem_sdiff.mpr ⟨v,m⟩) t
  · simpa only [if_neg j,if_pos m] using (z _ m _ (mem_sdiff.mpr ⟨r,j⟩) t.symm).symm
  simpa only [if_neg j,if_neg m] using
    g _ (mem_sdiff.mpr ⟨r,j⟩) _ (mem_sdiff.mpr ⟨v,m⟩) t

#print axioms row
#print axioms columns
#print axioms add_block
end Bounds87.Stable
