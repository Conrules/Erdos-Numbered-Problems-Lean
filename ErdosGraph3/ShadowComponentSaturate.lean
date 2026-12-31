import ErdosGraph3.ShadowComponentBase

/-!
# Padding by entire components

For a small configuration with the prescribed vertex
budget, take a largest extension still within budget.
Every edge with two points in that union is already
present. In particular all components touched by the
starting edges have total size less than k.
-/

noncomputable section
namespace Bounds1178.Components
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Single Bounds1178.Angles
open scoped Classical

variable {V : Type} {H B S E F D : Finset (Finset V)} {h k κ n r m t : ℕ}
  {e f g j : Finset V} {i x y z u v : V} {ε δ : ℝ}

lemma finish (a : Sparse H h k) (p : F ⊆ H) (q : #F ≤ k)
    (s : #(points F) ≤ #F*h+3) :
    ∃ S, F ⊆ S ∧ S ⊆ H ∧ #S < k ∧ #(points S) ≤ #S*h+3 ∧
      ∀ g ∈ H, 2 ≤ #(points S ∩ g) → g ∈ S := by
  let P := H.powerset.filter (fun S => F ⊆ S ∧ #S ≤ k ∧ #(points S) ≤ #S*h+3)
  have y : F ∈ P := mem_filter.mpr ⟨mem_powerset.mpr p,Subset.refl _,q,s⟩
  obtain ⟨S,w,z⟩ := exists_max_image P card ⟨_,y⟩
  obtain ⟨b,c,i,j⟩ := mem_filter.mp w
  have m := mem_powerset.mp b
  have d : #S < k := by
    by_contra! n
    have r := le_antisymm i n
    rw [r] at j
    exact (not_lt.mpr j) (a.wide m r)
  refine ⟨S,c,m,d,j,?_⟩
  intro g t u
  by_contra n
  have o := card_insert_of_notMem n
  have l := card_union_add_card_inter (points S) g
  rw [← extend,a.shape.size t] at l
  have v : insert g S ∈ P :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset t m),c.trans (subset_insert _ _),by omega,
      by rw [o,Nat.add_mul,one_mul]; omega⟩
  have k1 := z _ v
  omega

theorem component_limit (a : Sparse H h k) (p : F ⊆ H) (q : #F ≤ k)
    (s : #(points F) ≤ #F*h+3) : #(F.biUnion (component H)) < k := by
  obtain ⟨S,b,_,m,_,t⟩ := finish a p q s
  have y : Shut H S := by
    intro e f i j w
    have r : e ⊆ points S := fun _ z => Trim.in_union i z
    exact t f j (w.trans (card_le_card (inter_subset_inter r (Subset.refl f))))
  exact lt_of_le_of_lt (card_le_card (y.cover b)) m

lemma comp_size (a : Sparse H h k) (q : 1 ≤ k) (m : e ∈ H) :
    #(component H e) < k := by
  have v := component_limit a (singleton_subset_iff.mpr m) (by simpa using q)
    (by simp [points,a.shape.size m])
  simpa using v

#print axioms finish
#print axioms component_limit
#print axioms comp_size
end Bounds1178.Components
