import ErdosGraph3.SplitGameAction

/-!
# Termination using vertex credits alone

Crossings need no explicit edge budget if every crossing is
followed immediately by a paid action at the destination. In
particular with credits at most C the canonical intermediate
budgets are at most 2C, independently of any previous history.
-/

namespace Bounds562.Game

open Tree Kids

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

theorem short_accessible (x : Tree) :
    Acc Short x ∧ ∀ y, Step y x → Acc Short y := by
  induction x using termination.induction with
  | h x ih =>
    refine ⟨?_,fun y p => (ih y p).1⟩
    constructor
    intro y t
    rcases t with u|⟨z,p,q⟩
    · exact (ih y u).1
    exact (ih z p).2 y q

theorem short_wf : WellFounded Short := ⟨fun x => (short_accessible x).1⟩

theorem pull_wf {A B : Sort _} {R : A → A → Prop} {Q : B → B → Prop}
    (f : A → B) (t : WellFounded Q) (u : ∀ x y, R y x → Q (f y) (f x)) :
    WellFounded R := by
  have a : ∀ z : B, ∀ x, z = f x → Acc R x := by
    intro z
    induction z using t.induction with
    | h z ih =>
      rintro x rfl
      exact Acc.intro _ (fun y l => ih _ (u x y l) y rfl)
  exact ⟨fun x => a _ x rfl⟩

theorem paid_wf : WellFounded Paid :=
  pull_wf bank short_wf (fun _ _ h => h.funded)

theorem credit_budget (h : a ≤ k) (j : c ≤ k) : a+c ≤ 2*k := by omega

theorem no_paid_run (f : Nat → Tree) : ¬∀ n, Paid (f (n+1)) (f n) := by
  intro p
  have t : ∀ x : Tree, ∀ i, x = f i → False := by
    intro x
    induction x using paid_wf.induction with
    | h x ih =>
      rintro i rfl
      exact ih _ (p i) (i+1) rfl
  exact t _ 0 rfl

#print axioms paid_wf
#print axioms no_paid_run
end Bounds562.Game
