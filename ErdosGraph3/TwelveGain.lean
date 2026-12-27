import ErdosGraph3.TwelveAlternatives
import ErdosGraph3.TwelveLoss

/-!
# A strict increase in the leading lower coefficient near the square

Write R for the number of unlabelled rainbow copies of K(3,4).
Suppose there are twelve disjoint groups of size d−l. In each
prescribed target group, every core vertex has at most e missing
edges of the prescribed colour, counting its own missing loop.
For d ≥ 40000(l+e+1) we have
  R ≥ (110 + 1/42³)d⁶ − (120l(l+1) + 551(l+3e) + 1)d⁵.
The coefficient is above 110 when l² and e are both o(d).

This quantitative statement concerns a specified square. It
does not resolve existence in unrestricted balanced colourings.
Compare §5 of the second supplement by Javi Lopez
https://github.com/Javilop/erdos-811-bicliques/tree/ce280755b144f9bd8c643b74710f342fa1500d16/supplements/multiplicity
which gives the 110 leading term under density conditions.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d s e l : ℕ}

variable [Nonempty V]

theorem Core.lower (h : Core c U s e) (hc : Balanced c d) (hl : s+l = d)
    (hd : 40000*(l+e+1) ≤ d) :
    (110*42^3+1)*d^6 ≤ 42^3*(number c + loss l e*d^5) := by
  let p := (d+1199)/1200
  let q := (d-12*(l+1)+41)/42
  let r := 7*d/10
  let k := s-3*e
  let w := (7*d+7)/8
  have hp : q^2 ≤ p*r := by
    have h₁ : 1000*q ≤ 24*d := by unfold q; omega
    have h₂ : d ≤ 1200*p := by unfold p; omega
    have h₃ : 699*d ≤ 1000*r := by unfold r; omega
    linarith only [Nat.pow_le_pow_left h₁ 2,Nat.mul_le_mul h₂ h₃,Nat.zero_le (d^2)]
  have hq : 12*(l+1)+42*(q-1) < d := by unfold q; omega
  have hr : r+(l+1)+12*q ≤ d := by unfold r q; omega
  have hk : k+3*e ≤ s := by unfold k; omega
  have hw : w+3*e+13*(l+1)+144*p ≤ s := by unfold w p; omega
  have hh := h.alternatives hc hl hq hr hp hk hw
  rcases min_le_iff.mp hh with ha|ha
  · have hb := (regular_main (by omega : 99*d ≤ 100*s)
      (by unfold w; omega : 7*d ≤ 8*w)).trans ha
    linarith only [hb,Nat.zero_le (d^6),Nat.zero_le (loss l e*d^5)]
  have ho := outside_loss (by unfold k; omega : d ≤ k+(l+3*e))
    (by unfold q; omega : d ≤ 42*q+12*(l+1))
  exact ho.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ha _))

theorem Core.strict (h : Core c U s e) (hc : Balanced c d) (hl : s+l = d)
    (hd : 42^3*loss l e < d) :
    110*d^6 < number c := by
  have hs : 40000*(l+e+1) ≤ d := by
    unfold loss at hd
    omega
  have h₁ := h.lower hc hl hs
  have h₂ := Nat.mul_lt_mul_of_pos_right hd (Nat.pow_pos (by omega) : 0 < d^5)
  linarith only [h₁,h₂]

#print axioms Core.lower
#print axioms Core.strict
end Bounds811.Twelve
