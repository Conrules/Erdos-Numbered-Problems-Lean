import ErdosGraph3.RamseyOptimalSharp

/-!
# Two reductions of the catalogue of split trees

For a symmetric rule we may exchange any two branches. For a
rule that still distinguishes left and right at broad splits,
exchange them only when a singleton is present. Both types of
exchange lift through every sequence of minor operations.
-/

noncomputable section
namespace Bounds562.Step.Orbit
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

def Swappable (a : Bool) (p q : Shape) := a = true ∨ mass p = 1 ∨ mass q = 1

lemma Swappable.sub (e : Swappable a p q) (l : Minor u p) (r : Minor v q) :
    Swappable a u v := by
  have := l.le
  have := r.le
  have := positive u
  have := positive v
  unfold Swappable at *
  rcases e with e|e
  · exact .inl e
  exact .inr (by omega)

inductive Align (a : Bool) : Shape → Shape → Prop where
  | leaf : Align a tip tip
  | same {p q x y : Shape} : Align a p x → Align a q y → Align a (join p q) (join x y)
  | flip {p q x y : Shape} : Swappable a p q → Align a p x → Align a q y →
      Align a (join p q) (join y x)

lemma Align.sizes (h : Align a t u) : mass t = mass u ∧ span t = span u := by
  induction h with
  | leaf => exact ⟨rfl,rfl⟩
  | same _ _ i j => simp [mass,span,i.1,i.2,j.1,j.2]
  | flip _ _ _ i j => simp [mass,span,i.1,i.2,j.1,j.2,add_comm,max_comm]

lemma Align.defect (h : Align a t u) : gap t = gap u := by
  rw [gap,gap,h.sizes.1,h.sizes.2]

theorem Align.lift (g : Minor u t) (h : Align a t v) :
    ∃ w, Minor w v ∧ Align a u w := by
  induction g generalizing v with
  | refl => exact ⟨_,.refl _,h⟩
  | left _ ih =>
    cases h with
    | same x _ =>
      obtain ⟨w,l,e⟩ := ih x
      exact ⟨w,.left l,e⟩
    | flip _ x _ =>
      obtain ⟨w,l,e⟩ := ih x
      exact ⟨w,.right l,e⟩
  | right _ ih =>
    cases h with
    | same _ y =>
      obtain ⟨w,r,e⟩ := ih y
      exact ⟨w,.right r,e⟩
    | flip _ _ y =>
      obtain ⟨w,r,e⟩ := ih y
      exact ⟨w,.left r,e⟩
  | both p q i j =>
    cases h with
    | same x y =>
      obtain ⟨u,l,e⟩ := i x
      obtain ⟨w,r,b⟩ := j y
      exact ⟨_,.both l r,.same e b⟩
    | flip f x y =>
      obtain ⟨u,l,e⟩ := i x
      obtain ⟨w,r,b⟩ := j y
      exact ⟨_,.both r l,.flip (f.sub p q) e b⟩
  | trans _ _ i j =>
    obtain ⟨w,l,e⟩ := j h
    obtain ⟨x,r,b⟩ := i e
    exact ⟨x,.trans r l,b⟩

#print axioms Align.lift
end Bounds562.Step.Orbit
