import ErdosGraph3.SplitGameStep

/-!
# Attaching safe trees preserves accessibility

Use well-founded induction first on the maximum attaching
budget plus one, then on accessibility of the base, then on
the number of incident branches at the enlarged root. No
finite-branching assumption on the move relation is needed.
-/

namespace Bounds562.Game

open Tree Kids

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

theorem node_safe (j : ∀ d, d < k → Closed d)
    (u : ∀ z, Move z (node c l) → Stable k z) :
    ∀ b : Nat, ∀ m : Kids, m.count = b → Group k l m → Safe (node c m) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    rintro m rfl h
    exact safe_of_moves (fun _ g => step j u h (fun n v => ih n.count v n rfl) g)

theorem stable_intro (j : ∀ d, d < k → Closed d)
    (u : ∀ z, Move z x → Stable k z) : Stable k x := by
  intro y p
  cases p with
  | root h t =>
    subst_vars
    exact node_safe j u _ _ rfl t

theorem closed (k : Nat) : Closed k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x a
    unfold Safe at a
    induction a with
    | intro x _ j => exact stable_intro ih j

theorem graft (u : Safe x) (v : Safe (node c l)) (e : Nat) :
    Safe (node c (cons e x l)) :=
  attach_one (closed (e+1)) u v (Nat.lt_succ_self _)

#print axioms closed
#print axioms graft
end Bounds562.Game
