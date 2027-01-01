import ErdosGraph3.SplitGameLink

/-!
# Pulling out a branch of the enlarged tree

An edge selected on the right was either attached or matched.
Removing the selected edge (and its partner if present)
leaves the alignment on the rest of the incident branches.
-/

namespace Bounds562.Game

open Tree Kids

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

variable {R : Nat → Nat → Prop} {Q : Nat → Tree → Prop}

theorem Track.right (h : Track R Q l m) (p : Pick d x m r) :
    (Q d x ∧ Track R Q l r) ∨
      ∃ e y s, Pick e y l s ∧ R e d ∧ Link R Q y x ∧ Track R Q s r := by
  induction h using Track.rec (motive_1 := fun _ _ _ => True) generalizing r with
  | root => trivial
  | nil => cases p
  | pair v j t _ ih =>
    cases p with
    | first => exact .inr ⟨_,_,_,.first _,v,j,t⟩
    | next _ _ p =>
      rcases ih p with ⟨u,w⟩|⟨_,_,_,k,z,g,f⟩
      · exact .inl ⟨u,.pair v j w⟩
      exact .inr ⟨_,_,_,.next _ _ k,z,g,.pair v j f⟩
  | extra g t ih =>
    cases p with
    | first => exact .inl ⟨g,t⟩
    | next _ _ p =>
      rcases ih p with ⟨u,w⟩|⟨_,_,_,k,z,o,f⟩
      · exact .inl ⟨u,.extra g w⟩
      exact .inr ⟨_,_,_,k,z,o,.extra g f⟩

theorem Track.lookup_right (h : Track R Q l m) (p : Has m d x) :
    Q d x ∨ ∃ e y, Has l e y ∧ R e d ∧ Link R Q y x := by
  obtain ⟨r,t⟩ := p
  rcases h.right t with ⟨u,_⟩|⟨e,y,s,j,k,a,_⟩
  · exact .inl u
  exact .inr ⟨e,y,⟨s,j⟩,k,a⟩

#print axioms Track.right
end Bounds562.Game
