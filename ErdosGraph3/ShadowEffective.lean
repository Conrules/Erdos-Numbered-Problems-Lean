import ErdosGraph3.ShadowDensity

/-!
# An explicit scale for bounding (7,4)-free triple systems

All quantities in explicit_bound are finite, including the
recursive vertex threshold from the rainbow-square argument.
The sample size t² is independent of the number k of steps
used to obtain the cut estimate.
-/

noncomputable section
namespace Bounds1178
open Finset SimpleGraph Bounds810
open scoped Classical

open Goodman Filter Bounds810.Cuts

variable {n t k : ℕ} {H : Finset (Finset (Fin n))}
  {η ε θ r δ : ℝ}

lemma card_fin_le (A : Finset (Fin n)) : #A ≤ n := by
  simpa using card_le_univ A

theorem explicit_bound (h : BES H) (pn : 0 < n) (pt : 0 < t)
    (a : 0 < θ) (b : 0 < r) (d : 0 < δ) (w : threshold θ r k δ ≤ n) :
    18*(#H:ℝ) ≤ (1+3*penalty t (θ+2*r+(ratio θ r)^k+δ))*(n:ℝ)^2 + 11*n := by
  have := ratio_pos a b
  refine density h pn ?_ (by positivity) pt
  intro F sub m
  exact cut_of fun A B => finite_cut a b (latin (h.mono sub) m) k d w
    (card_fin_le A) (card_fin_le B)

theorem choose_penalty (e : 0 < ε) :
    ∃ t : ℕ, 0 < t ∧ ∃ η : ℝ, 0 < η ∧ penalty t η ≤ 2*ε := by
  obtain ⟨t,u⟩ := exists_nat_gt (1 / ε)
  have a : 0 < (t:ℝ) := lt_trans (by positivity) u
  have w : 1/(t:ℝ) < ε := (div_lt_iff₀ a).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ e).mp u)
  refine ⟨t,by exact_mod_cast a,ε / ((3:ℝ)^(t^2)+1),by positivity,?_⟩
  rw [penalty,mul_div_cancel₀ _ (by positivity)]
  linarith only [w]

theorem small_cut (e : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Finset (Finset (Fin n))}, BES H → Linear H →
      Cut (graph H) (η*(n:ℝ)^2) := by
  filter_upwards [half_density e] with n a
  intro H h m
  exact cut_of fun A B => a (latin h m) A B (card_fin_le A) (card_fin_le B)

#print axioms explicit_bound
#print axioms choose_penalty
#print axioms small_cut
end Bounds1178
