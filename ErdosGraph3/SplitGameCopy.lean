import ErdosGraph3.SplitGameFunding

/-!
# Lifting a credit-only expenditure

The labels on the input edges do not constrain the choice of a
copy. Only the original branch itself must match. The output
can be pruned after an ordinary funded expenditure to attain
the desired canonical assignment of budgets.
-/

namespace Bounds562.Game

open Tree Kids

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

def Present (l : Kids) (x : Tree) := ∃ e, Has l e x

inductive Copy (c : Nat) (l : Kids) : Tree → Prop where
  | root {a : Nat} {m : Kids} (h : a < c)
      (sub : ∀ d x, Has m d x → ¬Present l x → Copy c l x) : Copy c l (node a m)

theorem Copy.positive (g : Copy c l x) : 0 < c := by
  cases g with
  | root h _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) h

theorem lift_copy (h : Reserve c l m) (g : Copy c l x) :
    ∃ y, Grow c m y ∧ Below (bank x) y := by
  induction g with
  | @root a n v _ ih =>
    let P := fun d x => Has m d x ∨ Grow c m x
    have f : ∀ d x, Has (fund a n) d x → ∃ e y, d ≤ e ∧ Below x y ∧ P e y := by
      intro d x j
      obtain ⟨i,t,u,rfl,rfl⟩ := funded j
      by_cases k : Present l t
      · obtain ⟨e,w⟩ := k
        obtain ⟨b,q,z⟩ := h e t w
        exact ⟨b,bank t,z a v,.refl _,.inl q⟩
      obtain ⟨y,w,s⟩ := ih i t u k
      exact ⟨_,y,Nat.le_refl _,s,.inr w⟩
    obtain ⟨p,r,t⟩ := realize (P := P) _ f
    exact ⟨node a p,.root v (fun e y s j => (t e y s).resolve_left j),
      .root (Nat.le_refl _) r⟩

#print axioms lift_copy
end Bounds562.Game
