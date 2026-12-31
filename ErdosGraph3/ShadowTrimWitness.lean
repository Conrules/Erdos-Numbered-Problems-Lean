import ErdosGraph3.ShadowTrimConflict

/-!
# Two disjoint high-load neighbourhoods are impossible

A deficit b at a centre can be certified using at most
b neighbours. Two witnesses through the same vertex,
of total deficit k−2, use at most k edges. Padding
therefore forces the closed stars to intersect.
-/

noncomputable section
namespace Bounds1178.Trim
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H E F : Finset (Finset V)} {h k κ n r a b d : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {ε δ : ℝ}

lemma star_size (s : Sparse H h (κ+3)) (p : e ∈ H) : #(star H e) < κ+3 := by
  have u : #(star H e) = #(rivals H e)+1 := ext_card (Subset.refl _)
  by_contra! q
  obtain ⟨F,b,c⟩ := exists_subset_card_eq (show κ+2 ≤ #(rivals H e) by omega)
  have t := ext_union s.shape p b
  have g := ext_weight b
  have y := s.wide (insert_subset p (b.trans (filter_subset _ _)))
    ((ext_card b).trans (congrArg (· + 1) c))
  rw [c,show κ+2+1=κ+3 by omega,Nat.mul_add,Nat.mul_one] at t
  omega

lemma witness (s : Shape H h) (p : e ∈ H) (t : b ≤ load H e) :
    ∃ F ⊆ star H e, e ∈ F ∧ #F ≤ b+1 ∧ #(F.biUnion id)+b ≤ #F*(h+1)+1 := by
  have v : ∃ Y ⊆ rivals H e, #Y ≤ b ∧ b ≤ ∑ f ∈ Y, excess e f := by
    by_cases w : b ≤ #(rivals H e)
    · obtain ⟨Y,m,c⟩ := exists_subset_card_eq w
      exact ⟨Y,m,c.le,c.ge.trans (ext_weight m)⟩
    · exact ⟨rivals H e,Subset.refl _,le_of_not_ge w,t⟩
  obtain ⟨Y,m,c,w⟩ := v
  refine ⟨insert e Y,insert_subset_insert e m,mem_insert_self _ _,?_,?_⟩
  · rw [ext_card m]
    omega
  · rw [ext_card m]
    exact (Nat.add_le_add_left w _).trans (ext_union s p m)

lemma stars_meet (s : Sparse H h (κ+3)) (z : κ+3 ≤ #(links H x))
    (p : e ∈ links H x) (u : κ/2 < load H e)
    (q : f ∈ links H x) (v : κ/2 < load H f) :
    ∃ g ∈ star H e, g ∈ star H f := by
  obtain ⟨i,j⟩ := mem_filter.mp p
  obtain ⟨l,m⟩ := mem_filter.mp q
  obtain ⟨E,b,t,c,y⟩ := witness s.shape i (show κ/2+1 ≤ load H e by omega)
  obtain ⟨F,d,w,r,hf⟩ := witness s.shape l (show κ-κ/2 ≤ load H f by omega)
  by_contra! a
  have o : Disjoint E F := disjoint_left.mpr (fun g G U => a g (b G) (d U))
  have k := card_union_of_disjoint o
  have g := union_incident (in_union t j) (in_union w m)
  have A : x ∈ (E ∪ F).biUnion id := in_union (mem_union_left _ t) j
  have B := padding s (union_subset (b.trans (star_subset i)) (d.trans (star_subset l)))
    (show #(E ∪ F) ≤ κ+3 by omega) A z
  rw [union_biUnion,k,Nat.add_mul] at B
  omega

#print axioms star_size
#print axioms witness
#print axioms stars_meet
end Bounds1178.Trim
