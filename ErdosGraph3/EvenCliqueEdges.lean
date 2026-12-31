import ErdosGraph3.EvenCliqueCapacity
import ErdosGraph3.EvenCircuitCount

/-!
# Counting the extra edges inside the fibres

Use ordered representatives i<j for the new edges. These
pairs are disjoint from the original incidences.
-/

noncomputable section
namespace Bounds572.Clique
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n t q : ℕ}

def pairs (L : Type) [Fintype L] (t : ℕ) : Finset (L × Fin t × Fin t) :=
  (univ : Finset L) ×ˢ ((univ : Finset (Fin t × Fin t)).filter fun p => p.1 < p.2)

def inner (P : Type) (v : L × Fin t × Fin t) : Sym2 (Vertex P L t) :=
  s(Sum.inr (v.1,v.2.1),Sum.inr (v.1,v.2.2))

lemma inner_injective [Fintype L] : Set.InjOn (inner P) (↑(pairs L t) : Set (L × Fin t × Fin t)) := by
  rintro ⟨l,i,j⟩ h ⟨k,a,b⟩ w e
  simp [pairs] at h w
  simp [inner] at e
  grind

lemma pair_count [Fintype L] :
    #((pairs L t).image (inner P)) = Fintype.card L * t.choose 2 := by
  rw [card_image_of_injOn inner_injective,pairs,card_product,card_univ,
    Fintype.card_product_filter_lt,Fintype.card_fin]

lemma separate [Fintype L] (E : Finset (P × (L × Fin t))) :
    Disjoint (E.image link) ((pairs L t).image (inner P)) := by
  rw [Finset.disjoint_left]
  intro e a b
  obtain ⟨j,_,rfl⟩ := mem_image.mp a
  obtain ⟨l,_,w⟩ := mem_image.mp b
  simp [inner,link] at w

theorem count [Fintype P] [Fintype L] [NeZero k]
    (h : FlatRange R k) (w : t < k) (b : Fintype.card P + Fintype.card L * t ≤ n)
    {E : Finset (P × (L × Fin t))} (u : ∀ a ∈ E, R a.1 a.2.1) :
    #E + Fintype.card L * t.choose 2 ≤ ex n k := by
  refine le_trans ?_ (padded (avoids h w) (by simpa [Vertex] using b))
  rw [← pair_count (P := P),← card_image_of_injective E link_injective,← card_union_of_disjoint
    (separate E)]
  apply card_le_card
  intro e i
  rcases mem_union.mp i with l|l
  · obtain ⟨p,c,rfl⟩ := mem_image.mp l
    exact mem_edgeFinset.mpr (u p c)
  obtain ⟨p,c,rfl⟩ := mem_image.mp l
  have e : p.2.1 < p.2.2 := by simpa [pairs] using c
  exact mem_edgeFinset.mpr (show (host R t).Adj (.inr (p.1,p.2.1)) (.inr (p.1,p.2.2)) from
    ⟨rfl,ne_of_lt e⟩)

#print axioms inner_injective
#print axioms pair_count
#print axioms separate
#print axioms count
end Bounds572.Clique
