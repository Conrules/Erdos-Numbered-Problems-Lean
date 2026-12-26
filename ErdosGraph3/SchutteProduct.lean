import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Integer midpoint bounds for ratios of binomial coefficients

The terms of two falling factorials are paired from opposite ends.
This gives an elementary substitute for approximating a logarithmic
integral. Every comparison below is over the natural numbers.
-/

namespace Bounds902.Product

private theorem amgm (x y : ℕ) : 4*(x*y) ≤ (x+y)^2 := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    have eq : (x+(x+u))^2 = 4*(x*(x+u))+u^2 := by ring
    omega
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    have eq : (y+u+y)^2 = 4*((y+u)*y)+u^2 := by ring
    omega

theorem pair {p q x y h : ℕ} (mid : q*(x+y) ≤ 2*p*h) :
    (p+q)^2*(x*y) ≤ p^2*((x+h)*(y+h)) := by
  by_cases ht : x+y = 0
  · simp [show x = 0 by omega]
  have line : (p+q)*(x+y) ≤ p*(x+y+2*h) := by
    rw [Nat.add_mul,Nat.mul_add p (x+y),show p*(2*h) = 2*p*h by ring]
    exact Nat.add_le_add_left mid _
  have aux : (x+y+2*h)^2*(x*y) ≤ ((x+h)*(y+h))*(x+y)^2 := by
    have ine := Nat.mul_le_mul_left (h*(x+y+h)) (amgm x y)
    have eq : (x+y+2*h)^2*(x*y) + h*(x+y+h)*(x+y)^2 =
        ((x+h)*(y+h))*(x+y)^2 + h*(x+y+h)*(4*(x*y)) := by ring
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.pos_of_ne_zero ht) (n := 2))
  calc
    _ = ((p+q)*(x+y))^2*(x*y) := by ring
    _ ≤ (p*(x+y+2*h))^2*(x*y) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left line _)
    _ = p^2*((x+y+2*h)^2*(x*y)) := by ring
    _ ≤ p^2*(((x+h)*(y+h))*(x+y)^2) := Nat.mul_le_mul_left _ aux
    _ = _ := by ring

private theorem peel {n : ℕ} (hn : 0 < n) (k : ℕ) :
    n.descFactorial (k+1) = n*(n-1).descFactorial k := by
  cases n with
  | zero => omega
  | succ n => exact Nat.succ_descFactorial_succ n k

/-- One block of 2t consecutive terms. -/
theorem block {p q v h t : ℕ} (len : 2*t ≤ v)
    (mid : q*(2*v+1-2*t) ≤ 2*p*h) :
    (p+q)^(2*t)*v.descFactorial (2*t) ≤ p^(2*t)*(v+h).descFactorial (2*t) := by
  induction t generalizing v with
  | zero => simp
  | succ t ih =>
    have big : 0 < v := by omega
    have e : 2*(v-1)+1-2*t = 2*v+1-2*(t+1) := by omega
    have inner := ih (v := v-1) (by omega) (by rw [e]; exact mid)
    have outer := pair (x := v) (y := v-(2*t+1)) (p := p) (q := q) (h := h)
      (by rw [show v+(v-(2*t+1)) = 2*v+1-2*(t+1) by omega]; exact mid)
    rw [show 2*(t+1) = 2*t+1+1 by omega,
        Nat.descFactorial_succ v, Nat.descFactorial_succ (v+h),
        peel big,peel (show 0 < v+h by omega),
        show v+h-(2*t+1) = v-(2*t+1)+h by omega,
        show v+h-1 = v-1+h by omega]
    calc
      _ = ((p+q)^2*(v*(v-(2*t+1)))) *
          ((p+q)^(2*t)*(v-1).descFactorial (2*t)) := by ring
      _ ≤ (p^2*((v+h)*(v-(2*t+1)+h))) *
          (p^(2*t)*(v-1+h).descFactorial (2*t)) := Nat.mul_le_mul outer inner
      _ = _ := by ring

/-- The product of equally spaced midpoint numerators. -/
def grid (a d : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (a-(2*i+1)*d) * grid a d i

private theorem split_df (v i j : ℕ) :
    v.descFactorial (i+j) = (v-i).descFactorial j * v.descFactorial i := by
  simpa only [Nat.add_sub_cancel_left] using
    (Nat.descFactorial_mul_descFactorial (n := v) (Nat.le_add_right i j)).symm

/-- Uniform midpoint bound. The scale of the two layer sizes is t-1,
so that all shifts by one at the ends are absorbed in the inequalities. -/
theorem blocks {a b d v h t M : ℕ} (hd : 0 < d) (ht : 1 ≤ t)
    (hb : b ≤ a) (wide : (2*M)*d ≤ a-b)
    (len : M*(2*t) ≤ v) (large : b*(t-1) ≤ d*h) (small : d*(v+h) ≤ a*(t-1)) :
    grid a d M ^ (2*t)*v.descFactorial (M*(2*t)) ≤
      grid (a-b) d M ^ (2*t)*(v+h).descFactorial (M*(2*t)) := by
  induction M with
  | zero => simp [grid]
  | succ M ih =>
    let k := M*(2*t)
    let p := a-b-(2*M+1)*d
    have km : k + 2*t ≤ v := by simpa [k,Nat.succ_mul] using len
    have wd : (2*M+1)*d ≤ a-b :=
      (Nat.mul_le_mul_right d (show 2*M+1 ≤ 2*(M+1) by omega)).trans wide
    have pre := ih ((Nat.mul_le_mul_right d (show 2*M ≤ 2*M+1 by omega)).trans wd)
      (show M*(2*t) ≤ v by unfold k at km; omega)
    have vbound : d*v ≤ (a-b)*(t-1) := by
      rw [Nat.mul_add] at small
      have sum : (a-b)*(t-1)+b*(t-1) = a*(t-1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hb]
      omega
    have cp : p+(2*M+1)*d = a-b := Nat.sub_add_cancel wd
    have cv : d*(2*(v-k)+1-2*t) ≤ 2*p*(t-1) := by
      have eq : d*(2*(v-k)+1-2*t) + 2*((2*M+1)*d)*(t-1) + (4*M+1)*d = 2*(d*v) := by
        have ee : 2*(v-k)+1-2*t + 2*(2*M+1)*(t-1) + (4*M+1) = 2*v := by
          have ex : 2*(2*M+1)*(t-1) + (4*M+1) + 1 = 2*k+2*t := by
            calc
              _ = (2*(2*M+1))*((t-1)+1) := by ring
              _ = _ := by rw [Nat.sub_add_cancel ht]; unfold k; ring
          omega
        have me := congrArg (fun z => d*z) ee
        change d*(_+_+_) = d*(2*v) at me
        rw [Nat.mul_add, Nat.mul_add] at me
        calc
          _ = d*(2*(v-k)+1-2*t)+d*(2*(2*M+1)*(t-1))+d*(4*M+1) := by ring
          _ = d*(2*v) := me
          _ = _ := by ring
      have pc : 2*p*(t-1)+2*((2*M+1)*d)*(t-1) = 2*((a-b)*(t-1)) := by
        rw [← cp]
        ring
      omega
    have step := block (v := v-k) (t := t) (q := b) (p := p) (h := h)
      (by omega) (by
        apply Nat.le_of_mul_le_mul_left _ hd
        calc
          _ = b*(d*(2*(v-k)+1-2*t)) := by ring
          _ ≤ b*(2*p*(t-1)) := Nat.mul_le_mul_left _ cv
          _ = 2*p*(b*(t-1)) := by ring
          _ ≤ 2*p*(d*h) := Nat.mul_le_mul_left _ large
          _ = _ := by ring)
    have abc : a-(2*M+1)*d = p+b := by unfold p; omega
    rw [grid,grid,abc,Nat.succ_mul M (2*t),split_df,split_df (v+h),
        show v+h-M*(2*t) = v-k+h by unfold k at *; omega, mul_pow, mul_pow]
    rw [mul_mul_mul_comm ((p+b)^(2*t)), mul_mul_mul_comm ((a-b-(2*M+1)*d)^(2*t))]
    exact Nat.mul_le_mul step pre

end Bounds902.Product
