import ErdosGraph3.CubeFibresProjection

/-!
# Replacing selected vertices by triples

Each base point has two ordinary copies. A point of S
has an extra copy. When two points of S are related, the
smaller extra copy can see just one point of the other
fibre. Thus there are seven edges between distinct related
triple fibres. The base relation is allowed to have loops.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {U : Type*} {S : Finset U} {R : U → U → Prop}

abbrev Point (S : Finset U) := (U × Bool) ⊕ S

def base : Point S → U
  | .inl x => x.1
  | .inr x => x.val

def label : Point S → Option Bool
  | .inl x => some x.2
  | .inr _ => none

lemma label_inj {x y : Point S} (b : base x = base y) (t : label x = label y) :
    x = y := by
  rcases x with ⟨x,i⟩|x <;> rcases y with ⟨y,j⟩|y <;> simp [base,label] at *
  · exact ⟨b,t⟩
  exact b

lemma small (S : Finset U) : Three (base (S := S)) := by
  intro f a t
  have e (i : Fin 4) : base (f 0) = base (f i) := by
    fin_cases i
    · rfl
    · exact t.1.1
    · exact t.1.2
    exact t.2
  have inj : Function.Injective (label ∘ f) :=
    fun i j u => a (label_inj ((e i).symm.trans (e j)) u)
  have q := Fintype.card_le_of_injective _ inj
  simp at q

lemma extra {a b c : Point S} (h : Triple base a b c) :
    ∃ s : S, base a = s.val ∧ (a = .inr s ∨ b = .inr s ∨ c = .inr s) := by
  obtain ⟨ab,ac,bc,p,q⟩ := h
  rcases a with ⟨x,i⟩|s
  · rcases b with ⟨y,j⟩|s
    · rcases c with ⟨z,k⟩|s
      · simp [base] at *
        cases i <;> cases j <;> cases k <;> grind
      exact ⟨s,q,.inr (.inr rfl)⟩
    exact ⟨s,p,.inr (.inl rfl)⟩
  exact ⟨s,rfl,.inl rfl⟩

variable [LinearOrder S]

def permit (s : S) (x : U × Bool) : Prop :=
  x.2 = false ∨ ∀ t : S, t.val = x.1 → t < s

def accepts : Point S → Point S → Prop
  | .inl _,.inl _ => True
  | .inl x,.inr s => permit s x
  | .inr s,.inl x => permit s x
  | .inr _,.inr _ => False

def liftGraph (S : Finset U) [LinearOrder S] {R : U → U → Prop}
    (sym : ∀ ⦃x y⦄, R x y → R y x) : SimpleGraph (Point S) where
  Adj x y := x ≠ y ∧ R (base x) (base y) ∧ accepts x y
  symm := by
    constructor
    rintro x y ⟨n,e,t⟩
    refine ⟨n.symm,sym e,?_⟩
    cases x <;> cases y <;> exact t
  loopless := ⟨fun _ h => h.1 rfl⟩

#print axioms label_inj
#print axioms small
#print axioms extra
end Bounds576
