import ErdosGraph3.SplitGamePlay

/-!
# Replacing edge budgets by sums of vertex credits

When each crossing is followed immediately by a paid action,
it suffices to track credits. For the simulation, assign each
edge the sum of its endpoint credits. All input edge labels
in this new version will be ignored.
-/

namespace Bounds562.Game

open Tree Kids

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

def credit : Tree → Nat
  | node c _ => c

mutual
  def bank : Tree → Tree
    | node c l => node c (fund c l)
  def fund (c : Nat) : Kids → Kids
    | nil => nil
    | cons _ x l => cons (c + credit x) (bank x) (fund c l)
end

theorem Pick.fund (h : Pick d x l r) (c : Nat) :
    Pick (c+credit x) (bank x) (Game.fund c l) (Game.fund c r) := by
  induction h with
  | first => exact .first _
  | next _ _ _ ih => exact .next _ _ ih

theorem Has.fund (h : Has l d x) (c : Nat) :
    Has (Game.fund c l) (c+credit x) (bank x) := by
  obtain ⟨r,t⟩ := h
  exact ⟨_,t.fund c⟩

theorem funded (h : Has (fund c l) d x) :
    ∃ e y, Has l e y ∧ d = c+credit y ∧ x = bank y := by
  induction l using Kids.rec (motive_1 := fun _ => True) with
  | node => trivial
  | nil => exact False.elim (Has.empty h)
  | cons e y l _ ih =>
    obtain ⟨r,p⟩ := h
    rw [fund] at p
    cases p with
    | first => exact ⟨e,y,Has.head e y l,rfl,rfl⟩
    | next _ _ t =>
      obtain ⟨i,u,k,a,b⟩ := ih ⟨_,t⟩
      exact ⟨_,_,k.tail e y,a,b⟩

#print axioms Pick.fund
#print axioms funded
end Bounds562.Game
