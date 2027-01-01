import ErdosGraph3.SplitGameGraft

/-!
# The crossing cases and the induction parameters

An internal crossing projects to a legal base move. Crossing
a graft leaves the base with one fewer incident branch. The
return edge then has budget strictly below the previous one,
allowing the smaller attachment bound at the new root.
-/

namespace Bounds562.Game

open Tree Kids

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

def Stable (k : Nat) (x : Tree) := ∀ y, Decor k x y → Safe y

def Closed (k : Nat) := ∀ x, Safe x → Stable k x

theorem attach_one (j : Closed k) (u : Safe x) (v : Safe (node c l)) (q : e < k) :
    Safe (node c (cons e x l)) :=
  j _ v _ (.root rfl (.extra ⟨q,u⟩ (Track.ident (fun _ => rfl) _)))

theorem step (j : ∀ d, d < k → Closed d)
    (u : ∀ z, Move z (node c l) → Stable k z)
    (h : Group k l m)
    (f : ∀ n : Kids, n.count < m.count → Group k l n → Safe (node c n))
    (g : Move y (node c m)) : Safe y := by
  cases g with
  | spend w =>
    obtain ⟨z,b,a⟩ := project_spend h w
    exact u z (.spend b) _ a
  | cross p v =>
    rcases h.right p with ⟨⟨q,s⟩,a⟩|⟨e,x,r,b,i,t,z⟩
    · exact attach_one (j _ q) (f _ p.less a) s v
    obtain ⟨a,n,rfl,k,w⟩ := t.out
    subst e
    subst a
    exact u _ (.cross b v) _ (.root rfl (.pair rfl (.root rfl z) w))

#print axioms attach_one
#print axioms step
end Bounds562.Game
