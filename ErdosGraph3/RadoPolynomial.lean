import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A polynomial bound for the entire deletion chain

K is the initial independence bound and p the number of deletions.
We aim for order at most (17 K^2 + 47 K) / 20. Powers of K clear
all denominators. The quartic credit is a lower estimate for the
cumulative savings, in units of 1 / (100 K^2). At p = floor(K/2)
it is larger than the amount permitted by induction.

The polynomial inequalities in this file are checked by expansion.
-/

namespace Bounds112.Potential

def target (K : ℤ) := 17*K^2 + 47*K
def scale (K : ℤ) := 100*K^2
def credit (K p : ℤ) := 100*K^2*p^2 - 94*K*p^3 - 28*p^4 - 120*K^2*p
def room (K p : ℤ) := K^2*p*(15*(2*K-p)-35)

def fees (K p : ℤ) :=
  K^2*(200*p*(2*K-p+1) + p*(p-1)*(30*K-10*p-30))

def floorSize (K p : ℤ) :=
  5*K^2*target K - scale K*p*(2*K-p+2) + credit K p

def rate (K p : ℤ) := 2*p*scale K + credit K p - credit K (p+1)

theorem fees_step (K p : ℤ) :
    fees K (p+1) = fees K p + 4*(K-p)*scale K + 2*room K p := by
  unfold fees room scale
  ring

theorem room_eq (K p : ℤ) :
    room K p = 5*K^2*(target (K-p) - target K) + scale K*p*(2*K-p+2) := by
  unfold room target scale
  ring

theorem rate_pos {K p : ℤ} (hp : 0 ≤ p) (hk : 2*p ≤ K) : 0 ≤ rate K p := by
  let r := K-2*p
  have hr : 0 ≤ r := by unfold r; omega
  have e : rate K p =
        28 + 94*r + 20*r^2 + 300*p +
        362*p*r + 812*p^2 + 282*p^2*r + 676*p^3 := by
    unfold rate scale credit r
    ring
  rw [e]
  positivity

theorem size_lower {K p : ℤ} (hK : 200 ≤ K) (hp : 0 ≤ p) (hk : 2*p ≤ K) :
    scale K * (2*(K-p+2)) ≤ floorSize K p := by
  let r := K-2*p
  have hr : 0 ≤ r := by unfold r; omega
  have e : floorSize K p - scale K * (2*(K-p+2)) =
        135*r^3 + 65*r^4 + 690*p*r^2 + 320*p*r^3 +
        1140*p^2*r + 560*p^2*r^2 + 600*p^3 + 386*p^3*r +
        24*p^4 + K^2*(20*K^2 - 100*K - 400) := by
    unfold floorSize target credit scale r
    ring
  have b : 0 ≤ 20*K^2 - 100*K - 400 := by nlinarith
  rw [← sub_nonneg,e]
  positivity

set_option maxHeartbeats 1000000 in
theorem budget_poly {K p : ℤ} (hp : 0 ≤ p) (hk : 2*p ≤ K) :
    scale K * (fees K p + 2*(K-p+2)*credit K p) ≤ rate K p * floorSize K p := by
  let r := K-2*p
  have hr : 0 ≤ r := by unfold r; omega
  have e : rate K p * floorSize K p - scale K * (fees K p + 2*(K-p+2)*credit K p) =
        6580*r^3 + 24470*r^4 + 12690*r^5 +
        1700*r^6 + 30520*p*r^2 + 186400*p*r^3 +
        202490*p*r^4 + 27370*p*r^5 + 43120*p^2*r +
        500880*p^2*r^2 + 1057960*p^2*r^3 + 157850*p^2*r^4 +
        970*p^2*r^5 + 16800*p^3 + 547128*p^3*r +
        2463004*p^3*r^2 + 434600*p^3*r^3 + 2620*p^3*r^4 +
        189632*p^4 + 2607816*p^4*r + 582692*p^4*r^2 +
        2960*p^4*r^3 + 279880*p^5*r + 22772*p^5*r^2 +
        43384*p^6*r + p^5*(5000*(p-6)^2 + 344*p^2 + 2528*p + 810400) := by
    unfold rate floorSize scale fees credit target r
    ring
  rw [← sub_nonneg,e]
  positivity

theorem overshoot {K p : ℤ} (h : 100 ≤ p) (hK : K = 2*p ∨ K = 2*p+1) :
    room K p < credit K p := by
  let t := p-100
  have ht : 0 ≤ t := by unfold t; omega
  rw [← sub_pos]
  rcases hK with rfl|rfl
  · rw [show credit (2*p) p - room (2*p) p =
        60000000 + 5800000*t + 138000*t^2 + 1260*t^3 + 4*t^4 by
        unfold credit room t
        ring]
    positivity
  · rw [show credit (2*p+1) p - room (2*p+1) p =
        61938500 + 5898885*t + 139395*t^2 + 1266*t^3 + 4*t^4 by
        unfold credit room t
        ring]
    positivity

#print axioms budget_poly
end Bounds112.Potential
