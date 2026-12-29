import ErdosGraph3.WengerField

/-!
# A bipartite incidence graph with unique three-edge paths

One part indexes rows and the other columns. We transfer the
field calculation to graph paths in both possible directions.
-/

noncomputable section
namespace Bounds766.Wenger
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {F : Type*} [Field F]

abbrev Vertices (F : Type*) := Point F ⊕ Point F

def cross : Vertices F → Vertices F → Prop
  | .inl x,.inr y => Inc x y
  | .inr y,.inl x => Inc x y
  | _,_ => False

def plane (F : Type*) [Field F] : SimpleGraph (Vertices F) where
  Adj := cross
  symm := by constructor; rintro (x|x) (y|y) e <;> exact e
  loopless := by constructor; rintro (x|x) <;> exact id

theorem two_colours : (plane F).IsBipartite := by
  refine ⟨Sum.elim (fun _ => 0) (fun _ => 1),?_⟩
  rintro (x|x) (y|y) e
  · exact False.elim e
  · exact zero_ne_one
  · exact one_ne_zero
  exact False.elim e

variable {x y : Point F} {a b u v : Vertices F}

lemma oriented (h : Route (plane F) (.inl x) (.inr y) (a,b)) :
    ∃ A B, a = .inr A ∧ b = .inl B ∧ Along x y A B := by
  cases a with
  | inl _ => exact False.elim h.1
  | inr A =>
    cases b with
    | inr _ => exact False.elim h.2.2.1
    | inl B =>
      exact ⟨_,_,rfl,rfl,h.1,h.2.1,h.2.2.1,
        fun e => h.2.2.2.1 (congrArg Sum.inr e),
        fun e => h.2.2.2.2 (congrArg Sum.inl e)⟩

lemma unique_forward (r : Route (plane F) (.inl x) (.inr y) (a,b))
    (s : Route (plane F) (.inl x) (.inr y) (u,v)) : a = u ∧ b = v := by
  obtain ⟨A,B,rfl,rfl,p⟩ := oriented r
  obtain ⟨U,V,rfl,rfl,q⟩ := oriented s
  have m := p.unique q
  exact ⟨congrArg Sum.inr m.1,congrArg Sum.inl m.2⟩

theorem clear_plane : Clear (plane F) := by
  constructor
  · rintro (x|x) (y|y) a b r e
    · exact e
    · obtain ⟨_,_,_,_,h⟩ := oriented r
      exact h.apart e
    · obtain ⟨_,_,_,_,h⟩ := oriented (rev r)
      exact h.apart e
    exact e
  rintro (x|x) (y|y) a b u v r s
  · cases a <;> cases b <;> simp [Route,plane,cross] at r
  · exact unique_forward r s
  · exact (unique_forward (rev r) (rev s)).symm
  cases a <;> cases b <;> simp [Route,plane,cross] at r

#print axioms two_colours
#print axioms unique_forward
#print axioms clear_plane
end Bounds766.Wenger
