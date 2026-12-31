import ErdosGraph3.ConfigQuotient

/-!
# Erdős 1157: a closed form whenever v > (r−1)s

For every r,s ≥ 2 this gives the exact answer for every n
on one side of the transition at v = (r−1)s. Both the
quotient and the remainder affect the finite maximum.
The other parameter ranges of #1157 are not settled here.
-/

noncomputable section
namespace Bounds1157
open Finset Filter
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}

def answer (n r v s : ℕ) :=
  let h := r-1
  let a := v-h*s
  let d := (s-1)/a
  let b := (s-1)%a
  if n < v then n.choose r else max (s-1) ((d*n+b)/(h*d+1))

theorem long_range (hr : 2 ≤ r) (hs : 2 ≤ s) (hv : (r-1)*s < v) (n : ℕ) :
    ex n r v s = answer n r v s := by
  unfold answer
  dsimp only
  split
  next p => exact short_host p r s
  next p =>
    let h := r-1
    let a := v-h*s
    have hh : 0 < h := by unfold h; omega
    have ha : 0 < a := Nat.sub_pos_of_lt hv
    have b : s = ((s-1)/a)*a+(s-1)%a+1 := by
      have := Nat.mod_add_div (s-1) a
      rw [mul_comm _ a]
      omega
    have y : h*s+a = v := Nat.add_sub_of_le hv.le
    have w := exact_quotient hh ha b (Nat.mod_lt _ ha) (y.le.trans (le_of_not_gt p))
    rw [y,show h+1=r by unfold h; omega] at w
    exact w

theorem exact_interval (hh : 0 < h) (ha : 0 < a) (hs : 2 ≤ s) (p : h*s+a ≤ n) :
    ex n (h+1) (h*s+a) s =
      max (s-1) (((s-1)/a*n+(s-1)%a)/(h*((s-1)/a)+1)) := by
  have b := Nat.mod_add_div (s-1) a
  exact exact_quotient hh ha (by rw [mul_comm _ a]; omega) (Nat.mod_lt _ ha) p

theorem nineteen_eight (p : 19 ≤ n) :
    ex n 3 19 8 = max 7 ((2*n+1)/5) :=
  exact_quotient (h := 2) (a := 3) (d := 2) (b := 1) (s := 8)
    (by decide) (by decide) (by decide) (by decide) p

#print axioms long_range
#print axioms exact_interval
#print axioms nineteen_eight
end Bounds1157
