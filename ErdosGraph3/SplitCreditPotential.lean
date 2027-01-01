import ErdosGraph3.SplitGameCredit
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Local credit for the split construction

We use a decreasing potential instead of tracking cumulative
counts in Section 12.5 of Hexagon 2612.02598v2. A pending copy
carries the old pre energy plus the entire promotion allowance.
Its first arrival can then use this allowance with no increase.
The analytic energy inequalities remain hypotheses.
-/

noncomputable section
namespace Bounds562.Game.Site

structure Cost where
  t : ℕ
  ins : ℝ
  promo : ℝ
  σ : ℝ
  ins_nonneg : 0 ≤ ins
  promo_nonneg : 0 ≤ promo
  pos : 0 < σ

structure State (P : Cost) where
  roles : ℕ
  stock : ℕ
  pending : Bool
  energy : ℝ
  roles_le : roles ≤ P.t
  stock_le : stock ≤ P.t
  floor : -1 ≤ energy

variable {P : Cost} {x y z : State P} {A D : ℝ} {n : ℕ}

def reserve (P : Cost) := P.ins + P.σ

def value (P : Cost) := P.promo + P.t * reserve P + 2*P.σ

def hold (x : State P) := if x.pending then P.σ else 0

def potential (x : State P) :=
  x.energy + 1 + (P.t - (x.stock:ℝ))*reserve P +
    (P.t - (x.roles:ℝ))*value P + hold x

def remaining (x : State P) := ⌊potential x / P.σ⌋₊

theorem reserve_pos (P : Cost) : 0 < reserve P :=
  add_pos_of_nonneg_of_pos P.ins_nonneg P.pos

theorem value_pos (P : Cost) : 0 < value P := by
  have := P.pos
  have := P.promo_nonneg
  have := reserve_pos P
  unfold value
  positivity

theorem hold_range (x : State P) : 0 ≤ hold x ∧ hold x ≤ P.σ := by
  unfold hold
  split <;> simp [P.pos.le]

theorem stock_room (x : State P) : 0 ≤ (P.t:ℝ)-x.stock :=
  sub_nonneg.mpr (Nat.cast_le.mpr x.stock_le)

theorem role_room (x : State P) : 0 ≤ (P.t:ℝ)-x.roles :=
  sub_nonneg.mpr (Nat.cast_le.mpr x.roles_le)

theorem nonneg (x : State P) : 0 ≤ potential x :=
  add_nonneg (add_nonneg (add_nonneg (by linarith only [x.floor])
    (mul_nonneg (stock_room x) (reserve_pos P).le))
    (mul_nonneg (role_room x) (value_pos P).le)) (hold_range x).1

#print axioms value_pos
#print axioms nonneg
end Bounds562.Game.Site
