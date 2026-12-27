import ErdosGraph3.LineLongSupport
import ErdosGraph3.LineCritical
import ErdosGraph3.LineThree

/-!
# A family of upper bounds for Erdős #934

Write j = ⌊t/2⌋. Let j ≥ 5 and choose integers L ≥ 1, b
such that Lb ≤ j and 2^b ≥ 32L. If the line graph of G has
diameter at most t and the maximum degree is at most d > 0,
the number of edges is strictly less than

  3d^t / (2(1 + L/(15·16^j))).

The theorem h_long rounds the right side up for the edge
forcing threshold. For t ≥ 10 one may always take L = 1.
Larger choices of L are possible as the diameter grows.

This improves the coefficient in the walk argument by C. Davis,
github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-934-line-diameter/GAP.md.
Here the additional ingredient is an estimate for pairs of
sign patterns restricted to the complement of a support row.
The sharp coefficient remains open.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

open SimpleGraph

theorem long_diameter {V : Type*} [Fintype V] {t d L b : ℕ}
    (G : SimpleGraph V) (g : Growth (t/2) L b) (hd : 0 < d)
    (cap : ∀ x, (G.neighborSet x).ncard ≤ d) (h : ¬ HasFarEdges G t) :
    2*(15*16^(t/2)+L)*G.edgeSet.ncard < 45*16^(t/2)*d^t := by
  have ht := g.start
  obtain ⟨n,rfl⟩ : ∃ n, t = n+2 := ⟨t-2,by omega⟩
  by_contra! many
  have mpos : 0 < G.edgeSet.ncard := by
    by_contra! hz
    rw [show G.edgeSet.ncard = 0 by omega,mul_zero] at many
    exact (not_le_of_gt (by positivity)) many
  have vpos : 0 < vol G := by unfold vol; positivity
  obtain ⟨a⟩ := root_of_vol G vpos
  have hc (x : V) : deg G x ≤ (d:ℝ) := Nat.cast_le.mpr (cap x)
  have hm : (d:ℝ)^(n+2) ≤ critical ((n+2)/2) L*vol G := density_threshold many
  obtain ⟨B⟩ := a.support_long (critical_pos _ _).le hc hm h
  exact g.exclude (a.walk.realizes n) (by omega) (by omega) B

def threshold (t d L : ℕ) : ℕ :=
  (45*16^(t/2)*d^t + 2*(15*16^(t/2)+L) - 1) / (2*(15*16^(t/2)+L))

theorem from_ceiling {a b m : ℕ} (pos : 0 < b) (h : (a+b-1)/b ≤ m) : a ≤ b*m := by
  have l := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le h)
  rw [Nat.succ_mul,Nat.mul_comm m b] at l
  omega

theorem far_long {V : Type*} [Fintype V] {t d L b : ℕ}
    (G : SimpleGraph V) (g : Growth (t/2) L b) (hd : 0 < d)
    (cap : ∀ x, (G.neighborSet x).ncard ≤ d)
    (many : threshold t d L ≤ G.edgeSet.ncard) :
    HasFarEdges G t := by
  by_contra bad
  have h := long_diameter G g hd cap bad
  exact h.not_ge (from_ceiling (by positivity) many)

theorem h_long {t L b : ℕ} (g : Growth (t/2) L b) (d : ℕ) (hd : 0 < d) :
    h t d ≤ threshold t d L := by
  unfold h
  apply Nat.sInf_le
  exact fun _ G cap many => far_long G g hd cap many

theorem h_ten {t : ℕ} (ht : 10 ≤ t) (d : ℕ) (hd : 0 < d) :
    h t d ≤ threshold t d 1 :=
  h_long (b := 5) ⟨by omega,le_rfl,by omega,by norm_num⟩ d hd
#print axioms long_diameter
#print axioms far_long
#print axioms h_long
#print axioms h_ten
end Bounds934
