import ErdosGraph3.SplitGameSimulate

/-!
# No infinite play, even with free lowering and pruning

One step permits arbitrary label decreases, pruning and
permutations both before and after a primitive move. Each step
must include a crossing or a credit expenditure. This is the
abstract tree game of Lemma 12.1 in Hexagon 2612.02598v2,
without the two global bounds on the size of an individual
replacement or on the budgets of newly created edges.
-/

namespace Bounds562.Game

open Tree Kids

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

def Step (y x : Tree) : Prop :=
  ∃ u v, Below u x ∧ Move v u ∧ Below y v

theorem Step.of_move (t : Move y x) : Step y x := ⟨x,y,.refl _,t,.refl _⟩

theorem Step.lift (p : Step y x) (h : Below x z) : ∃ v, Move v z ∧ Below y v := by
  obtain ⟨_,_,a,b,c⟩ := p
  obtain ⟨u,g,l⟩ := simulate (a.trans h) b
  exact ⟨u,g,c.trans l⟩

theorem below_accessible (x : Tree) : ∀ y, Below y x → Acc Step y := by
  induction x using move_wf.induction with
  | h x ih =>
    intro y g
    constructor
    intro z p
    obtain ⟨u,w,t⟩ := p.lift g
    exact ih u w z t

theorem termination : WellFounded Step := ⟨fun x => below_accessible x x (.refl _)⟩

theorem no_infinite_play (f : Nat → Tree) : ¬∀ i, Step (f (i+1)) (f i) := by
  intro p
  have t : ∀ x : Tree, ∀ i, x = f i → False := by
    intro x
    induction x using termination.induction with
    | h x ih =>
      rintro i rfl
      exact ih _ (p i) (i+1) rfl
  exact t _ 0 rfl

#print axioms termination
#print axioms no_infinite_play
end Bounds562.Game
