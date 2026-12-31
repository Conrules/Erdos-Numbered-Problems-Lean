import ErdosGraph3.ConfigLinkDeficit

/-!
# Every vertex link of a minimal obstruction is deficient

The faces through a vertex are exactly the ones obtained
by adjoining that vertex to faces in its link. Removing all
incident edges loses strictly fewer faces than edges. The
binomial expansion theorem now bounds degrees from below.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


lemma insert_faces (i : e ∈ faces (link F x) u) :
    x ∉ e ∧ insert x e ∈ faces F (u+1) := by
  obtain ⟨g,h,b,c⟩ := mem_faces.mp i
  obtain ⟨f,w,rfl⟩ := mem_image.mp h
  obtain ⟨p,q⟩ := mem_filter.mp w
  have a : x ∉ e := fun y => notMem_erase _ _ (b y)
  exact ⟨a,mem_faces.mpr ⟨f,p,insert_subset q (b.trans (erase_subset _ _)),
    by rw [card_insert_of_notMem a,c]⟩⟩

theorem Deficit.at_vertex (a : Deficit F (u+1)) (i : x ∈ ground F) :
    #(faces (link F x) u) < #(link F x) := by
  obtain ⟨e,p,q⟩ := mem_biUnion.mp i
  have b : incident F x ⊆ F := filter_subset _ _
  have z : (incident F x).Nonempty := ⟨e,mem_filter.mpr ⟨p,q⟩⟩
  let U := (faces (link F x) u).image (insert x)
  have h : #U = #(faces (link F x) u) := by
    apply card_image_of_injOn
    intro f m g l d
    have j := congrArg (fun t : Finset V => t.erase x) d
    change (insert x f).erase x = (insert x g).erase x at j
    rwa [erase_insert (insert_faces m).1,erase_insert (insert_faces l).1] at j
  have s : U ⊆ faces F (u+1) := by
    intro f m
    obtain ⟨g,j,rfl⟩ := mem_image.mp m
    exact (insert_faces j).2
  have d : Disjoint U (faces (F \ incident F x) (u+1)) := by
    refine disjoint_left.mpr ?_
    intro f m w
    obtain ⟨g,_,rfl⟩ := mem_image.mp m
    obtain ⟨t,j,k,_⟩ := mem_faces.mp w
    obtain ⟨l,n⟩ := mem_sdiff.mp j
    exact n (mem_filter.mpr ⟨l,k (mem_insert_self x g)⟩)
  have y := a.gap (sdiff_ssubset b z) s d
  rw [h,Finset.sdiff_sdiff_eq_self b] at y
  rwa [link_card]

theorem Deficit.degree {A : Finset (Finset (Fin n))} {z : Fin n}
    (a : Deficit A (u+1)) (w : Uniform A (r+1)) (q : u ≤ r) (i : z ∈ ground A) :
    (r+u).choose r < #(link A z) := by
  by_contra! b
  exact (a.at_vertex i).not_ge (expansion (link_uniform w z) q b)

#print axioms Deficit.at_vertex
#print axioms Deficit.degree
end Bounds1157.Links
