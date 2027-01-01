import ErdosGraph3.SplitGameProject

/-!
# Projecting a paid action through attachments

A decoration consists of arbitrary grafts of safe trees, each
on an edge of budget strictly below k. Even if every branch
copied is a graft, the projected operation still decreases
the base credit and is a legal paid action.
-/

namespace Bounds562.Game

open Tree Kids

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

def Graft (k d : Nat) (x : Tree) := d < k ∧ Safe x

abbrev Decor (k : Nat) := Link Eq (Graft k)
abbrev Group (k : Nat) := Track Eq (Graft k)

theorem project_spend (h : Group k l m) (g : Grow c m x) :
    ∃ y, Grow c l y ∧ Decor k y x := by
  induction g with
  | @root a n v _ ih =>
    let P := fun d x => Has l d x ∨ Grow c l x
    have f : ∀ d x, Has n d x → Graft k d x ∨
        ∃ e y, e = d ∧ Decor k y x ∧ P e y := by
      intro d x j
      by_cases z : Has m d x
      · rcases h.lookup_right z with b|⟨e,y,p,r,u⟩
        · exact .inl b
        exact .inr ⟨e,y,r,u,.inl p⟩
      obtain ⟨y,w,t⟩ := ih d x j z
      exact .inr ⟨d,y,rfl,t,.inr w⟩
    obtain ⟨p,r,u⟩ := project (R := Eq) (Q := Graft k) (P := P) n f
    exact ⟨node a p,.root v (fun e y s t => (u e y s).resolve_left t),.root rfl r⟩

#print axioms project_spend
end Bounds562.Game
