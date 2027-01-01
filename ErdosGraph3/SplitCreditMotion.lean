import ErdosGraph3.SplitCreditBudget

/-!
# Combining local energy changes with global termination

Each new site in a replacement must come from a paid change
of the acting site, unless an entire old branch is copied.
Only a receiver or the current site acts. No uniform bound on
the number of sites or on branching enters this argument.
-/

noncomputable section
namespace Bounds562.Game.Site

variable {P : Cost} {x y z : State P} {A D : ℝ} {n : ℕ}

open Bounds562.Game.Tree Kids
variable {u v w : Tree} {l m r : Kids}

inductive Replace (x : State P) (l : Kids) : Tree → Prop where
  | root {y : State P} {m : Kids} (h : Change y x)
      (sub : ∀ d v, Has m d v → ¬Present l v → Replace x l v) :
      Replace x l (node (remaining y) m)

theorem Replace.copy (h : Replace x l u) : Copy (remaining x) l u := by
  induction h with
  | root t _ ih => exact .root t.lt ih

inductive Update (P : Cost) : Tree → Tree → Prop where
  | localSite {x : State P} {l : Kids} {v : Tree} (h : Replace x l v) :
      Update P v (node (remaining x) l)
  | receiver {x : State P} {l r m : Kids} {c d e : ℕ} {v : Tree}
      (p : Pick d (node (remaining x) m) l r) (h : Replace x (cons e (node c r) m) v) :
      Update P v (node c l)

theorem Update.action (h : Update P v u) : Action v u := by
  cases h with
  | localSite t => exact .here t.copy
  | receiver p t => exact .there p t.copy

def Motion (P : Cost) (v u : Tree) : Prop :=
  ∃ a b, Below a u ∧ Update P b a ∧ Below v b

theorem Motion.paid (h : Motion P v u) : Paid v u := by
  obtain ⟨a,b,j,k,t⟩ := h
  exact ⟨a,b,j,k.action,t⟩

theorem motion_wf (P : Cost) : WellFounded (Motion P) :=
  pull_wf id paid_wf (fun _ _ h => h.paid)

theorem stop {A : Type} (tree : A → Tree) (valid done : A → Prop)
    (s : A) (h : valid s)
    (u : ∀ x, valid x → ¬done x → ∃ y, valid y ∧ Motion P (tree y) (tree x)) :
    ∃ x, valid x ∧ done x := by
  have f := pull_wf (R := fun y x => Motion P (tree y) (tree x)) tree
    (motion_wf P) (fun _ _ t => t)
  induction s using f.induction with
  | h s ih =>
    by_cases t : done s
    · exact ⟨s,h,t⟩
    obtain ⟨y,j,k⟩ := u s h t
    exact ih y k j

#print axioms Replace.copy
#print axioms motion_wf
#print axioms stop
end Bounds562.Game.Site
