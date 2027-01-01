import ErdosGraph3.SplitGamePruning

/-!
# Transitivity of pruning up to reordering

A chosen incident branch on the left lifts to a distinct
incident branch on the right. Removing these partners retains
the embedding needed both for composition and for crossings.
-/

namespace Bounds562.Game

open Tree Kids

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

theorem Fits.pick (h : Fits l m) (p : Pick d x l r) :
    ∃ e y s, Pick e y m s ∧ d ≤ e ∧ Below x y ∧ Fits r s := by
  induction p generalizing m with
  | first =>
    cases h with
    | add t v u k => exact ⟨_,_,_,t,v,u,k⟩
  | next _ _ _ ih =>
    cases h with
    | add t v u k =>
      obtain ⟨e,y,s,p,i,z,r⟩ := ih k
      obtain ⟨n,b,c⟩ := t.swap p
      exact ⟨e,y,n,b,i,z,.add c v u r⟩

theorem Fits.lookup (h : Fits l m) (p : Has l d x) :
    ∃ e y, Has m e y ∧ d ≤ e ∧ Below x y := by
  obtain ⟨r,t⟩ := p
  obtain ⟨e,y,s,q,u,v,_⟩ := h.pick t
  exact ⟨e,y,⟨s,q⟩,u,v⟩

theorem Below.trans (h : Below x y) (t : Below y z) : Below x z := by
  induction h using Below.rec (motive_2 := fun l m _ => ∀ n, Fits m n → Fits l n)
      generalizing z with
  | root v _ ih =>
    cases t with
    | root p q => exact .root (Nat.le_trans v p) (ih _ q)
  | empty => exact .empty _
  | add p v _ _ ih j _ r =>
    obtain ⟨_,_,_,q,u,a,b⟩ := r.pick p
    exact .add q (Nat.le_trans v u) (ih a) (j _ b)

#print axioms Fits.pick
#print axioms Below.trans
end Bounds562.Game
