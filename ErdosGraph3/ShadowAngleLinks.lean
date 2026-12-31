import ErdosGraph3.ShadowAngleAverage

/-!
# Returning to the shadow

Between two distinct link blocks each covered pair
produces a different completing edge of a triangle.
Each directed angle has a unique root.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

lemma covered (a : Shape H h) (l : Linear H h) (s : Fork H i e f) :
    weight (graph H).Adj (part i e) (part i f) ≤ Energy.mass (completions H e f) := by
  apply Nat.cast_le.mpr
  change #(crossPairs H i e f) ≤ _
  refine card_le_card_of_injOn (pick H) ?_ (Many.injective s a l)
  intro p m
  obtain ⟨x,y,d,_,_,u,b,c⟩ := Many.data m
  refine mem_filter.mpr ⟨u,⟨i,s.fst,s.snd⟩,⟨_,y,c⟩,⟨_,b,x⟩,?_⟩
  intro z h1 h2 h3
  have q : i = z := by
    by_contra w
    exact s.ne (l.unique a s.left s.right s.fst h1 s.snd h2 w)
  subst z
  exact (apart s a l m).1 (l.unique a u s.left h3 b s.fst x d)

lemma sum_links [Fintype V] (a : Shape H h) (l : Linear H h)
    (w : Finset V × Finset V → ℝ) :
    ∑ i, ∑ p ∈ inside (angles H) (links H i), w p = ∑ p ∈ angles H, w p := by
  simp only [inside,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  rintro ⟨e,f⟩ m
  obtain ⟨x,t⟩ := (valid H).fork m
  have q (i : V) : (e ∈ links H i ∧ f ∈ links H i) ↔ i = x := by
    constructor
    · rintro ⟨u,v⟩
      by_contra d
      exact t.ne (l.unique a t.left t.right (mem_filter.mp u).2 t.fst
        (mem_filter.mp v).2 t.snd d)
    · rintro rfl
      exact ⟨mem_filter.mpr ⟨t.left,t.fst⟩,mem_filter.mpr ⟨t.right,t.snd⟩⟩
  simp [q]

lemma link_pairs (H : Finset (Finset V)) (i : V) :
    Energy.mass (inside (angles H) (links H i)) + Energy.mass (links H i) ≤
      (Energy.mass (links H i))^2 := by
  rw [sq]
  exact_mod_cast inside_size (valid H) (links H i)

#print axioms covered
#print axioms sum_links
#print axioms link_pairs
end Bounds1178.Angles
