import ErdosGraph3.LinePrice
import ErdosGraph3.LineLongGraph

/-!
# Edge-distance upper bounds at every diameter t ≥ 4

Erdős #934. For positive d put j = ⌊t/2⌋ and take the following L and D.

  j = 2, 3, 4, 5, 6      L = 1, D = 36, 15, 9, 6, 5 respectively.
  j ≥ 7                   D = 5, L = max { l | l⌈log₂(76l)⌉ ≤ j }.

Then the estimate proved here is

  h_t(d) ≤ ⌈3d^t / (2(1 + 2L/(D·16^j)))⌉.

In particular this covers both parities for every t ≥ 4.
LineRefined treats t = 3. The sharp coefficients remain open.

Compared with C. Davis's walk estimate, the additive term in
the denominator inside the parentheses gains a factor at least
50L/9, with L growing on the order of j/log j. See saving_compare
in LinePrice and multiplier_bound in LineSavings. The earlier
bound of Cambie et al. can be better at small d.

References include arXiv:2103.11898 and
github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-934-line-diameter/GAP.md.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

open SimpleGraph

theorem certified_edges {V : Type*} [Fintype V] {t d L D : ℕ}
    (G : SimpleGraph V) (ht : 2 ≤ t) (hD : 0 < D) (s : Saving (t/2) L D) (hd : 0 < d)
    (cap : ∀ x, (G.neighborSet x).ncard ≤ d) (h : ¬ HasFarEdges G t) :
    2*(D*16^(t/2)+2*L)*G.edgeSet.ncard < 3*(D*16^(t/2))*d^t := by
  obtain ⟨n,rfl⟩ : ∃ n, t = n+2 := ⟨t-2,by omega⟩
  by_contra! many
  have mpos : 0 < G.edgeSet.ncard := by
    by_contra! hz
    rw [show G.edgeSet.ncard = 0 by omega,mul_zero] at many
    exact (not_le_of_gt (by positivity)) many
  have vpos : 0 < vol G := by unfold vol; positivity
  obtain ⟨a⟩ := root_of_vol G vpos
  have hc (x : V) : deg G x ≤ (d:ℝ) := Nat.cast_le.mpr (cap x)
  have hm : (d:ℝ)^(n+2) ≤ price ((n+2)/2) L D*vol G := price_threshold hD many
  have hp : 0 ≤ price ((n+2)/2) L D := by unfold price; positivity
  obtain ⟨B⟩ := a.support_long hp hc hm h
  exact saving_excludes hD s (a.walk.realizes n) (by omega) (by omega) B

def limitEdges (t d L D : ℕ) : ℕ :=
  (3*(D*16^(t/2))*d^t + 2*(D*16^(t/2)+2*L) - 1) / (2*(D*16^(t/2)+2*L))

def bound (t d : ℕ) := limitEdges t d (numerator (t/2)) (denominator (t/2))

theorem far_certified {V : Type*} [Fintype V] {t d L D : ℕ}
    (G : SimpleGraph V) (ht : 2 ≤ t) (hD : 0 < D) (s : Saving (t/2) L D)
    (hd : 0 < d) (cap : ∀ x, (G.neighborSet x).ncard ≤ d)
    (many : limitEdges t d L D ≤ G.edgeSet.ncard) :
    HasFarEdges G t := by
  by_contra bad
  have h := certified_edges G ht hD s hd cap bad
  exact h.not_ge (from_ceiling (by positivity) many)

theorem far_all {V : Type*} [Fintype V] {t d : ℕ}
    (G : SimpleGraph V) (ht : 4 ≤ t) (hd : 0 < d)
    (cap : ∀ x, (G.neighborSet x).ncard ≤ d)
    (many : bound t d ≤ G.edgeSet.ncard) :
    HasFarEdges G t :=
  far_certified G (by omega) (denominator_pos _) (saving_all (t/2) (by omega)) hd cap many

theorem h_certified {t L D : ℕ} (ht : 2 ≤ t) (hD : 0 < D)
    (s : Saving (t/2) L D) (d : ℕ) (hd : 0 < d) :
    h t d ≤ limitEdges t d L D := by
  unfold h
  apply Nat.sInf_le
  exact fun _ G cap many => far_certified G ht hD s hd cap many

theorem h_all {t : ℕ} (ht : 4 ≤ t) (d : ℕ) (hd : 0 < d) :
    h t d ≤ bound t d :=
  h_certified (by omega) (denominator_pos _) (saving_all (t/2) (by omega)) d hd

theorem h_multiplier {t L : ℕ} (ht : 14 ≤ t) (hl : 1 ≤ L)
    (fit : L*Nat.clog 2 (76*L) ≤ t/2) (d : ℕ) (hd : 0 < d) :
    h t d ≤ limitEdges t d L 5 :=
  h_certified (by omega) (by decide) (save_wide (by omega) hl fit) d hd
#print axioms certified_edges
#print axioms far_all
#print axioms h_certified
#print axioms h_all
#print axioms h_multiplier
end Bounds934
