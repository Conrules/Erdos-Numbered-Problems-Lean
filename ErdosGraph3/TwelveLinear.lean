import ErdosGraph3.TwelveGain
import ErdosGraph3.TwelvePrune

/-!
# Linear error budgets between groups

Write R for the number of unlabelled rainbow copies. If each of
the twelve groups omits at least d+1 vertices and at most C*d
ordered pairs between different groups have the wrong colour,
then R/d⁶ ≥ 110 + 1/42³ − 1/a above an explicit threshold.
In particular no local bound on the errors is necessary.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d C a l r : ℕ}


def linearThreshold (C a : ℕ) : ℕ :=
  let l := 11*C + C*(100000*a)
  100000*a * (loss l C + l + C + 1)

theorem linear_parameters (ha : 0 < a)
    (hd : 100000*a * (loss l C + l + C + 1) ≤ d)
    (hr : r*(100000*a) ≤ d) :
    40000*(l+(C+r)+1) ≤ d ∧ a*loss l (C+r) ≤ d := by
  have h₁ := Nat.mul_le_mul_right (loss l C + l + C + 1) (show 100000 ≤ 100000*a by omega)
  have h₂ := Nat.mul_le_mul_left r (show 100000 ≤ 100000*a by omega)
  constructor
  · omega
  have h₃ : 100000*a*loss l C ≤ d :=
    (Nat.mul_le_mul_left _ (by omega : loss l C ≤ loss l C + l + C + 1)).trans hd
  have he : loss l (C+r) = loss l C + 1653*r := by unfold loss; omega
  rw [he]
  linarith only [h₃,hr,Nat.zero_le d]

variable [Nonempty V] {τ : V → I}

theorem linear_lower (hc : Balanced c d) (ha : 0 < a)
    (hd : linearThreshold C a ≤ d)
    (hg : ∀ i, #(group τ i) ≤ 11*d) (he : #(errors c τ) ≤ C*d) :
    (110*42^3+1)*a*d^6 ≤ 42^3*(a*number c + d^6) := by
  let F := 100000*a
  let r := d/F
  let t := C*F
  let l := 11*C+t
  have hf : 0 < F := by unfold F; omega
  have hr : C*d ≤ t*(r+1) := by
    have h₁ : d < (r+1)*F := (Nat.div_lt_iff_lt_mul hf).mp (Nat.lt_succ_self _)
    unfold t
    rw [mul_assoc,mul_comm F]
    exact Nat.mul_le_mul_left _ h₁.le
  obtain ⟨h₁,h₂⟩ := linear_parameters (l := l) (C := C) (r := r) ha hd
    (Nat.div_mul_le_self _ _)
  have hl : l ≤ d := by have := Nat.zero_le l; have := Nat.zero_le r; omega
  have heq := Nat.sub_add_cancel hl
  have hs : d-l + 11*C + t ≤ d+1 := by rw [add_assoc]; exact heq.le.trans (Nat.le_succ d)
  obtain ⟨U,h,_⟩ := prune hc (by have := Nat.zero_le r; omega) hg he hr hs
  have hm := h.lower hc heq h₁
  linarith only [Nat.mul_le_mul_left a hm,Nat.mul_le_mul_right (d^5) h₂]

theorem above_110 (hc : Balanced c d) (hd : linearThreshold C (42^3+1) ≤ d)
    (hg : ∀ i, #(group τ i) ≤ 11*d) (he : #(errors c τ) ≤ C*d) :
    110*d^6 < number c := by
  have hm := linear_lower hc (by decide : 0 < 42^3+1) hd hg he
  have hn : 0 < d := by unfold linearThreshold at hd; dsimp only at hd; omega
  linarith only [hm,Nat.pow_pos hn (n := 6)]

#print axioms linear_lower
#print axioms above_110
end Bounds811.Twelve
