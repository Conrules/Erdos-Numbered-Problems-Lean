import ErdosGraph3.SplitCreditPotential

/-!
# Five ways to pay at a site

A decrease or a first arrival preserves the stored certificates.
An insertion uses one vacant slot. A comparison may clear three
slots. A promotion can clear everything and create a pending
copy. The bounds below are solely on the single updated site.
-/

noncomputable section
namespace Bounds562.Game.Site

variable {P : Cost} {x y z : State P} {A D : ℝ} {n : ℕ}

inductive Change (y x : State P) : Prop where
  | drop (r : y.roles = x.roles) (s : y.stock = x.stock) (p : y.pending = x.pending)
      (e : y.energy + P.σ ≤ x.energy)
  | insert (r : y.roles = x.roles) (s : y.stock = x.stock+1) (p : y.pending = x.pending)
      (e : y.energy ≤ x.energy+P.ins)
  | clear (r : y.roles = x.roles) (s : x.stock ≤ y.stock+3) (p : y.pending = x.pending)
      (e : y.energy + 3*reserve P + P.σ ≤ x.energy)
  | promote (r : y.roles = x.roles+1) (e : y.energy ≤ x.energy+P.promo)
  | arrive (r : y.roles = x.roles) (s : y.stock = x.stock)
      (p : x.pending = true) (q : y.pending = false) (e : y.energy ≤ x.energy)

theorem clear_enough (s : P.σ ≤ 1) (u : 20*(P.ins+1) ≤ A)
    (e : y.energy + A/2 ≤ x.energy) :
    y.energy + 3*reserve P + P.σ ≤ x.energy := by
  unfold reserve
  linarith only [s,u,e,P.ins_nonneg]

theorem promote_bound (r : y.roles = x.roles+1) (e : y.energy ≤ x.energy+P.promo) :
    potential y + P.σ ≤ potential x := by
  have j := mul_le_mul_of_nonneg_right
    (show (x.stock:ℝ) ≤ P.t from Nat.cast_le.mpr x.stock_le) (reserve_pos P).le
  have t := mul_nonneg (Nat.cast_nonneg (α := ℝ) y.stock) (reserve_pos P).le
  unfold potential value
  rw [r,Nat.cast_add,Nat.cast_one]
  linarith only [j,t,e,(hold_range x).1,(hold_range y).2]

theorem Change.decrease (t : Change y x) : potential y + P.σ ≤ potential x := by
  cases t with
  | promote r e => exact promote_bound r e
  | drop r s p e =>
    simp only [potential,hold,r,s,p]
    linarith only [e]
  | insert r s p e =>
    simp only [potential,hold,reserve,r,s,p,Nat.cast_add,Nat.cast_one]
    linarith only [e]
  | clear r s p e =>
    have u : (x.stock:ℝ) ≤ y.stock+3 := by exact_mod_cast s
    simp only [potential,hold,r,p]
    linarith only [mul_le_mul_of_nonneg_right u (reserve_pos P).le,e]
  | arrive r s p q e =>
    simp only [potential,hold,r,s,p,q,↓reduceIte,Bool.false_eq_true]
    linarith only [e]

#print axioms clear_enough
#print axioms Change.decrease
end Bounds562.Game.Site
