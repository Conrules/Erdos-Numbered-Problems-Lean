import ErdosGraph3.CubeCounting
import ErdosGraph3.CubeDegree
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős 86 with a fixed bound on the degree of the edge rules

Compare the open statement in Formal Conjectures
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/86.lean

The added hypothesis DegreeAtMost refers to algebraic degree over
F₂. It does not bound the vertex degrees of H. The conclusion
uses the original edge count and a non-induced copy of C₄. The
theorem applies, for example, to all cubic rules in every direction.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph Filter
variable {n d N : ℕ} {H : Graph n}

/-- Each directional indicator is a multilinear polynomial of degree
at most d over F₂ in the other n-1 inputs. -/
def DegreeAtMost (d : ℕ) (H : Graph n) : Prop :=
  ∃ a : Rules (Fin n), LowDegree d univ a ∧ edgeRule H = eval univ a

/-- The higher terms need only be invariant under same-side index swaps. -/
def SymmetricAbove (d : ℕ) (H : Graph n) : Prop :=
  ∃ a : Rules (Fin n), Level d univ a ∧ edgeRule H = eval univ a

theorem DegreeAtMost.symmetricAbove (h : DegreeAtMost d H) : SymmetricAbove d H := by
  obtain ⟨a,u,e⟩ := h
  exact ⟨a,u.level,e⟩

theorem graph_exceptions (pn : 0 < N) (a : SymmetricAbove d H) (q : ¬ cycleGraph 4 ⊑ H) :
    (exceptional N univ (edgeRule H)).card < limit d N := by
  obtain ⟨b,h,e⟩ := a
  have t := edge_square_free q
  rw [e] at t ⊢
  exact level_exceptional pn h t

theorem edge_bound_of_bias (hn : 0 < n) (pn : 0 < N)
    (g : H ≤ cube n)
    (b : (N : ℝ) * (∑ i, bias (edgeRule H) i) ≤ 8 * n) :
    (H.edgeSet.ncard : ℝ) ≤ (1/2 + 4 / N) * n * 2^(n-1) := by
  have w : 0 < (N : ℝ) := by exact_mod_cast pn
  have t : (∑ i, bias (edgeRule H) i) ≤ 8 / (N : ℝ) * n := by
    rw [div_mul_eq_mul_div,le_div_iff₀' w]
    exact b
  have u := edge_identity g
  have e : (2 : ℝ)^n = 2^(n-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [e] at u
  simp only [div_eq_mul_inv] at t
  rw [div_eq_mul_inv (4 : ℝ)]
  linear_combination ((2 : ℝ)^(n-1)/2)*t - u/4

theorem finite_graph_bound (hn : 0 < n) (pn : 0 < N) (m : N * limit d N ≤ n)
    (g : H ≤ cube n) (a : SymmetricAbove d H) (q : ¬ cycleGraph 4 ⊑ H) :
    (H.edgeSet.ncard : ℝ) ≤ (1/2 + 4 / N) * n * 2^(n-1) := by
  have b := sum_upper (graph_exceptions pn a q)
  rw [card_univ,Fintype.card_fin] at b
  apply edge_bound_of_bias hn pn g
  have c : (N : ℝ) * limit d N ≤ n := by exact_mod_cast m
  linarith only [b,c]

theorem erdos_86_symmetric_above (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ cube n → SymmetricAbove d H →
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      cycleGraph 4 ⊑ H := by
  obtain ⟨N,t⟩ := exists_nat_gt (4 / ε)
  have u : 0 < (N : ℝ) := lt_trans (by positivity) t
  have p : 0 < N := by exact_mod_cast u
  have f : 4 / N < ε := by
    rw [div_lt_iff₀ u,mul_comm]
    exact (div_lt_iff₀ hε).mp t
  filter_upwards [eventually_ge_atTop (N * limit d N + 1)] with n hn H g a b
  by_contra q
  have c := finite_graph_bound (show 0 < n by omega) p (by omega) g a q
  have w : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact (not_lt_of_ge (b.trans c)) (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (add_lt_add_right f _) w) (by positivity))

/-- The fixed-degree restriction of Erdős problem 86. -/
theorem erdos_86_bounded_degree (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ cube n → DegreeAtMost d H →
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      cycleGraph 4 ⊑ H := by
  filter_upwards [erdos_86_symmetric_above d ε hε] with _ t H g a
  exact t H g a.symmetricAbove

#print axioms graph_exceptions
#print axioms finite_graph_bound
#print axioms erdos_86_symmetric_above
#print axioms erdos_86_bounded_degree
end Bounds86
