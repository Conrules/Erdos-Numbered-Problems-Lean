import ErdosGraph3.SplitCreditMotion

/-!
# A tighter per-site credit allowance

Under 100(t+1)²(Cins+Cpr+A+10) ≤ D with A nonnegative
and σ ≤ 1, floor(D/(100σ)) bounds every local history from
a nonpositive, nonpending initial state. The bound uses no
global count of sites or copies.
-/

noncomputable section
namespace Bounds562.Game.Site

variable {P : Cost} {x y z : State P} {A D : ℝ} {n : ℕ}

theorem history_bound (s : P.σ ≤ 1) (a : 0 ≤ A)
    (b : 100*(P.t+1:ℝ)^2*(P.ins+P.promo+A+10) ≤ D)
    (f : ℕ → State P) (e : (f 0).energy ≤ 0)
    (p : (f 0).pending = false)
    (h : ∀ i < n, Change (f (i+1)) (f i)) :
    n + remaining (f n) ≤ ⌊D/(100*P.σ)⌋₊ := by
  apply (local_bound f e p h).trans
  unfold limit
  rw [show D/(100*P.σ) = D/100/P.σ by simp only [div_eq_mul_inv,mul_inv,mul_assoc]]
  exact Nat.floor_mono (div_le_div_of_nonneg_right (budget P s a b) P.pos.le)

def waiting (x : State P) (h : x.roles < P.t) : State P where
  roles := x.roles + 1
  stock := 0
  pending := true
  energy := x.energy + P.promo
  roles_le := h
  stock_le := Nat.zero_le _
  floor := x.floor.trans (le_add_of_nonneg_right P.promo_nonneg)

theorem deferred (h : x.roles < P.t) (r : y.roles = x.roles+1)
    (s : y.stock = 0) (p : y.pending = false) (e : y.energy ≤ x.energy + P.promo) :
    Change (waiting x h) x ∧ Change y (waiting x h) ∧ remaining y+2 ≤ remaining x := by
  have u : Change (waiting x h) x := .promote rfl le_rfl
  have v : Change y (waiting x h) := .arrive r s rfl p e
  exact ⟨u,v,Nat.le_trans (Nat.succ_le_succ v.lt) u.lt⟩

#print axioms history_bound
#print axioms deferred
end Bounds562.Game.Site
