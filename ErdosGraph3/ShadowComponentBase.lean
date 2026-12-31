import ErdosGraph3.ShadowOneJoint

/-!
# Components of the multiple-intersection graph

Connect distinct edges when they have at least two
common vertices. Two edges belong to the same component
if membership in every union of components agrees.
-/

noncomputable section
namespace Bounds1178.Components
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Single Bounds1178.Angles
open scoped Classical

variable {V : Type} {H B S E F D : Finset (Finset V)} {h k κ n r m t : ℕ}
  {e f g j : Finset V} {i x y z u v : V} {ε δ : ℝ}

def Shut (H F : Finset (Finset V)) : Prop :=
  ∀ ⦃e f⦄, e ∈ F → f ∈ H → 2 ≤ #(e ∩ f) → f ∈ F

def Same (H : Finset (Finset V)) (e f : Finset V) :=
  ∀ F, Shut H F → (e ∈ F ↔ f ∈ F)

lemma Same.refl (H : Finset (Finset V)) (e : Finset V) : Same H e e := fun _ _ => Iff.rfl

lemma Same.rev (p : Same H e f) : Same H f e := fun F s => (p F s).symm

lemma Same.trans (p : Same H e f) (q : Same H f g) : Same H e g :=
  fun F s => (p F s).trans (q F s)

lemma same_of_overlap (p : e ∈ H) (q : f ∈ H) (t : 2 ≤ #(e ∩ f)) : Same H e f :=
  fun _ s => ⟨fun m => s m q t,fun m => s m p (by rwa [inter_comm])⟩

def component (H : Finset (Finset V)) (e : Finset V) := H.filter (Same H e)

lemma mem_component : f ∈ component H e ↔ f ∈ H ∧ Same H e f := mem_filter

lemma center (p : e ∈ H) : e ∈ component H e := mem_component.mpr ⟨p,Same.refl _ _⟩

lemma comp_eq (p : Same H e f) : component H e = component H f := by
  ext g
  simp only [mem_component]
  exact ⟨fun ⟨m,t⟩ => ⟨m,p.rev.trans t⟩,fun ⟨m,t⟩ => ⟨m,p.trans t⟩⟩

lemma comp_disjoint (p : ¬Same H e f) : Disjoint (component H e) (component H f) := by
  refine disjoint_left.mpr fun g a b => ?_
  exact p ((mem_component.mp a).2.trans (mem_component.mp b).2.rev)

lemma Shut.cover (s : Shut H S) (p : F ⊆ S) : F.biUnion (component H) ⊆ S := by
  intro g m
  obtain ⟨e,i,j⟩ := mem_biUnion.mp m
  exact ((mem_component.mp j).2 S s).mp (p i)

#print axioms same_of_overlap
#print axioms comp_eq
#print axioms comp_disjoint
#print axioms Shut.cover
end Bounds1178.Components
