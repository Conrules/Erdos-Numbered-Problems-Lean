import ErdosGraph3.SplitGameRight

/-!
# Projecting an arbitrary finite forest

Given a branchwise justification, build a smaller forest by
omitting attachments and retaining a projected witness for
every other branch. Repeated copies are allowed.
-/

namespace Bounds562.Game

open Tree Kids

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

variable {R : Nat → Nat → Prop} {Q : Nat → Tree → Prop}

variable {P : Nat → Tree → Prop}

theorem project (m : Kids) (f : ∀ d x, Has m d x →
    Q d x ∨ ∃ e y, R e d ∧ Link R Q y x ∧ P e y) :
    ∃ l, Track R Q l m ∧ ∀ e y, Has l e y → P e y := by
  induction m using Kids.rec (motive_1 := fun _ => True) with
  | node => trivial
  | nil => exact ⟨nil,.nil,fun _ _ z => False.elim z.empty⟩
  | cons d x m _ ih =>
    obtain ⟨l,h,j⟩ := ih (fun e y z => f e y (z.tail d x))
    rcases f d x (Has.head _ _ _) with k|⟨e,y,a,b,c⟩
    · exact ⟨l,.extra k h,j⟩
    refine ⟨cons e y l,.pair a b h,?_⟩
    rintro i t ⟨_,u⟩
    cases u with
    | first => exact c
    | next _ _ p => exact j i t ⟨_,p⟩

theorem extend (l : Kids) (f : ∀ d x, Has l d x →
    ∃ e y, R d e ∧ Link R Q x y ∧ P e y) :
    ∃ m, Track R Q l m ∧ ∀ e y, Has m e y → P e y := by
  induction l using Kids.rec (motive_1 := fun _ => True) with
  | node => trivial
  | nil => exact ⟨nil,.nil,fun _ _ z => False.elim z.empty⟩
  | cons d x l _ ih =>
    obtain ⟨m,h,j⟩ := ih (fun e y z => f e y (z.tail d x))
    obtain ⟨e,y,a,b,c⟩ := f d x (Has.head _ _ _)
    refine ⟨cons e y m,.pair a b h,?_⟩
    rintro i t ⟨_,u⟩
    cases u with
    | first => exact c
    | next _ _ p => exact j i t ⟨_,p⟩

#print axioms project
#print axioms extend
end Bounds562.Game
