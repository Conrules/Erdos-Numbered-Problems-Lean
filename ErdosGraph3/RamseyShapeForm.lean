import ErdosGraph3.RamseyShapeLevels

/-!
# Realizing an ordered shape on a finite set

Every nonempty set determines a unique ordered shape. The
colouring below will only use that shape and, for caterpillars,
the set of splitting indices.
-/

noncomputable section
namespace Bounds562.Step
open Finset Bounds86 Bounds564.Cube
open scoped Classical

open Shape

variable {n k m r : ℕ} {i j : Fin n} {x y z : Word n}
  {S T L R A B U W : Finset (Word n)} {D E : Finset (Fin n)}
  {p q t u v w : Shape}

def Form : Finset (Word n) → Shape → Prop
  | S, tip => #S = 1
  | S, join p q => ∃ i L R, Split i L R ∧ S = L ∪ R ∧ Form L p ∧ Form R q

lemma Form.joined (s : Split i L R) (l : Form L p) (h : Form R q) :
    Form (L ∪ R) (join p q) := by
  rw [Form]
  exact ⟨i,L,R,s,rfl,l,h⟩

lemma Form.size (f : Form S t) : #S = mass t := by
  induction t generalizing S with
  | tip => rw [Form] at f; exact f
  | join p q a b =>
    rw [Form] at f
    obtain ⟨i,L,R,s,rfl,l,h⟩ := f
    rw [card_union_of_disjoint s.disjoint,mass,a l,b h]

lemma Form.nonempty (f : Form S t) : S.Nonempty :=
  card_pos.mp ((positive t).trans_eq f.size.symm)

theorem formed (h : S.Nonempty) : ∃ t, Form S t := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases j : #S = 1
    · exact ⟨tip,by rwa [Form]⟩
    have := card_pos.mpr h
    obtain ⟨i,L,R,s,rfl⟩ := split (show 2 ≤ #S by omega)
    obtain ⟨p,l⟩ := ih L (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,fun e =>
      s.small.1.ne (congrArg card e)⟩) s.left
    obtain ⟨q,g⟩ := ih R (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_right,fun e =>
      s.small.2.ne (congrArg card e)⟩) s.right
    exact ⟨_,Form.joined s l g⟩

lemma Form.unique (f : Form S t) (g : Form S u) : t = u := by
  have b := f.size.symm.trans g.size
  induction t generalizing u S with
  | tip => exact (single.mp (b.symm.trans rfl)).symm
  | join p q a h =>
    cases u with
    | tip => exact single.mp (b.trans rfl)
    | join v w =>
      rw [Form] at f g
      obtain ⟨i,L,R,s,rfl,l,r⟩ := f
      obtain ⟨j,A,B,z,d,e,y⟩ := g
      obtain ⟨rfl,rfl,rfl⟩ := s.unique z d
      rw [a l e (l.size.symm.trans e.size),h r y (r.size.symm.trans y.size)]

def model (S : Finset (Word n)) : Shape :=
  if h : S.Nonempty then (formed h).choose else tip

lemma Form.model_eq (f : Form S t) : model S = t := by
  rw [model,dif_pos f.nonempty]
  exact (formed f.nonempty).choose_spec.unique f

#print axioms formed
#print axioms Form.model_eq
end Bounds562.Step
