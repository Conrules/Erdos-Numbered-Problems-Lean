import ErdosGraph3.ShadowAngleSides

/-!
# New triangles from a single extension

For a new edge with a eligible earlier neighbours, the
number of ordered completions starting there is at most
2a−2, using the crossing bound in both directions.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

def step (A : Finset (Finset V × Finset V)) (g e f : Finset V) :=
  (g,e) ∈ A ∧ Tri g e f

lemma step_turn (v : Valid H A) (p : f ∈ H) (t : step A g e f) : step A e f g :=
  ⟨v.rot t.1 p t.2,t.2.rot⟩

lemma opposite (a : Shape H h) (l : Linear H h) (v : Valid H A)
    (s : S ⊆ H) (w : points S ∩ g = {x,y}) :
    cells (step A g) S S ⊆ cells Meet (group A g S x) (group A g S y) ∪
      cells Meet (group A g S y) (group A g S x) := by
  rintro ⟨e,f⟩ m
  obtain ⟨p,q,b⟩ := mem_cells.mp m
  have t := step_turn v (s q) b
  have z := (v.legal b.1).1
  have h1 : e ∈ prior A g S := mem_prior.mpr ⟨p,b.1⟩
  have h2 : f ∈ prior A g S := mem_prior.mpr ⟨q,v.rev (step_turn v z t).1⟩
  have r (i : V) (u : e ∈ group A g S i) (j : f ∈ group A g S i) : False := by
    have c := is_hinge A g S i
    have h3 : i ∈ e ∩ g := by rw [c u]; simp
    exact b.2.sep (mem_inter.mp h3).2 (c.at_point u) (c.at_point j)
  rcases member_side a l v w h1 with e1|e1 <;> rcases member_side a l v w h2 with f1|f1
  · exact (r _ e1 f1).elim
  · exact mem_union_left _ (mem_cells.mpr ⟨e1,f1,b.2.snd⟩)
  · exact mem_union_right _ (mem_cells.mpr ⟨e1,f1,b.2.snd⟩)
  · exact (r _ e1 f1).elim

lemma flip_meet (L M : Finset (Finset V)) :
    #(cells Meet L M) = #(cells Meet M L) := by
  have b : (fun e f : Finset V => Meet f e) = Meet := by
    funext e f
    exact propext ⟨Meet.rev,Meet.rev⟩
  have y := weight_flip Meet L M
  change weight (fun e f : Finset V => Meet f e) M L = _ at y
  rw [b,weight,weight] at y
  exact_mod_cast y.symm

theorem step_bound (a : Shape H h) (l : Linear H h) (v : Valid H A)
    (s : S ⊆ H) (m : g ∈ H) (n : g ∉ S) (w : points S ∩ g = {x,y})
    (d : x ≠ y) (t : 1 ≤ #(prior A g S)) (r : Loose (insert g S) h) :
    weight (step A g) S S + 2 ≤ 2*Energy.mass (prior A g S) := by
  obtain ⟨b,j⟩ := partition_sides a l v w d
  have u (z : V) : group A g S z ⊆ H :=
    (filter_subset _ (prior A g S)).trans ((filter_subset _ S).trans s)
  have c := hinge_bound (is_hinge A g S x) (is_hinge A g S y) d (u x) (u y) a l m j
    (by rw [b]; exact fun z => n (mem_prior.mp z).1) (by rwa [b])
    (by
      rw [b]
      exact fun _ i => r (i.trans (insert_subset_insert g (filter_subset _ S))))
  rw [b] at c
  have y1 := (card_le_card (opposite a l v s w)).trans (card_union_le _ _)
  rw [flip_meet] at y1 c
  unfold weight Energy.mass
  exact_mod_cast (show #(cells (step A g) S S)+2 ≤ 2 * #(prior A g S) by omega)

#print axioms step_turn
#print axioms opposite
#print axioms step_bound
end Bounds1178.Angles
