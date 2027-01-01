import ErdosGraph3.SplitGameCopy

/-!
# A credit-only action takes one or two funded moves

The active site can act at once, or enter any adjacent site
before paying there. The reverse edge is assigned one less
than its previous endpoint sum for the intermediate state.
-/

namespace Bounds562.Game

open Tree Kids

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

inductive Action : Tree → Tree → Prop where
  | here {c : Nat} {l : Kids} {x : Tree} (g : Copy c l x) : Action x (node c l)
  | there {c a d e : Nat} {l r m : Kids} {x : Tree} (p : Pick d (node a m) l r)
      (g : Copy a (cons e (node c r) m) x) : Action x (node c l)

def Paid (y x : Tree) : Prop :=
  ∃ u v, Below u x ∧ Action v u ∧ Below y v

def Short (y x : Tree) : Prop := Step y x ∨ ∃ v, Step v x ∧ Step y v

theorem Step.weaken (p : Step y x) (g : Below x u) (h : Below v y) : Step v u := by
  obtain ⟨a,b,l,m,r⟩ := p
  exact ⟨a,b,l.trans g,m,h.trans r⟩

theorem Short.weaken (p : Short y x) (g : Below x u) (h : Below v y) : Short v u := by
  rcases p with t|⟨z,a,b⟩
  · exact .inl (t.weaken g h)
  exact .inr ⟨z,a.weaken g (.refl _),b.weaken (.refl _) h⟩

theorem Action.funded (p : Action y x) : Short (bank y) (bank x) := by
  cases p with
  | here g =>
    obtain ⟨_,q,w⟩ := lift_copy (enough _ _) g
    exact .inl ⟨_,_,.refl _,.spend q,w⟩
  | @there c a d e l r m y j g =>
    have h := (enough a m).more e (node c r)
    obtain ⟨_,q,w⟩ := lift_copy h g
    have s : a-1+c < c+a := by have := g.positive; omega
    exact .inr ⟨_,Step.of_move (.cross (j.fund c) s),_,_,.refl _,.spend q,w⟩

theorem Paid.funded (p : Paid y x) : Short (bank y) (bank x) := by
  obtain ⟨_,_,l,t,r⟩ := p
  exact t.funded.weaken l.bank r.bank

#print axioms Action.funded
#print axioms Paid.funded
end Bounds562.Game
