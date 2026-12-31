import ErdosGraph3.ConfigLinkAssign

/-!
# Minimal obstructions to distinct representatives

If matching fails, take the smallest subfamily with too few
u-faces. It is connected by overlaps of size at least u.
More generally any deletion strands fewer faces than the
number of edges deleted.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


structure Deficit (F : Finset (Finset V)) (u : ℕ) : Prop where
  bad : #(faces F u) < #F
  minimal : ∀ ⦃S⦄, S ⊂ F → #S ≤ #(faces S u)

lemma alternative (H : Finset (Finset V)) (u : ℕ) :
    (∃ T, Projection H u T) ∨ ∃ F ⊆ H, Deficit F u := by
  by_cases w : ∀ F ⊆ H, #F ≤ #(faces F u)
  · exact Or.inl (matching w)
  right
  push Not at w
  obtain ⟨F,i,b⟩ := w
  let Z := H.powerset.filter (fun E => #(faces E u) < #E)
  obtain ⟨E,j,t⟩ := exists_min_image Z card ⟨F,mem_filter.mpr ⟨mem_powerset.mpr i,b⟩⟩
  obtain ⟨p,h⟩ := mem_filter.mp j
  have q := mem_powerset.mp p
  refine ⟨E,q,h,?_⟩
  intro S d
  by_contra! a
  exact (card_lt_card d).not_ge (t S
    (mem_filter.mpr ⟨mem_powerset.mpr (d.1.trans q),a⟩))

lemma faces_mono (u : ℕ) (m : S ⊆ F) : faces S u ⊆ faces F u := by
  intro e i
  obtain ⟨f,h,q⟩ := mem_faces.mp i
  exact mem_faces.mpr ⟨f,m h,q⟩

lemma Deficit.gap (a : Deficit F u) (m : E ⊂ F) {U : Finset (Finset V)}
    (w : U ⊆ faces F u) (d : Disjoint U (faces E u)) : #U < #(F \ E) := by
  have b := card_le_card (union_subset w (faces_mono u m.1))
  rw [card_union_of_disjoint d] at b
  have c := card_sdiff_add_card_eq_card m.1
  have j := a.minimal m
  have i := a.bad
  omega

lemma Deficit.connected (a : Deficit F u) (m : E ⊂ F) (q : E.Nonempty) :
    ∃ g ∈ F \ E, u ≤ #(ground E ∩ g) := by
  by_contra! i
  have d : Disjoint (faces (F \ E) u) (faces E u) := by
    refine disjoint_left.mpr ?_
    intro e j b
    obtain ⟨g,h,l,p⟩ := mem_faces.mp j
    obtain ⟨f,k,t,_⟩ := mem_faces.mp b
    have r := card_le_card (subset_inter (t.trans (member k)) l)
    exact (i g h).not_ge (p.ge.trans r)
  exact (a.gap m (faces_mono u sdiff_subset) d).not_ge (a.minimal (sdiff_ssubset m.1 q))

#print axioms alternative
#print axioms Deficit.gap
#print axioms Deficit.connected
end Bounds1157.Links
