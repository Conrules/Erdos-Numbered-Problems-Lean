import ErdosGraph3.CubeSymmetry
import ErdosGraph3.CubeDescent
import ErdosGraph3.CubeMass

/-!
# Erdős 86 for Boolean edge rules of arbitrary fixed degree

The density of a direction is the probability that its edge is
present. In a square-free system of degree at most d over F₂, fewer
than limit d N directions can have density at least 1/2 + 7/(2N).
Consequently the overall density is at most 1/2 + 4/N whenever
the number of coordinates is at least N times that threshold.
This gives the conjectured asymptotic bound within each fixed degree.

The argument proves more, since the coefficient layers above d may
be separately symmetric on the two sides of each pivot. The finite
bounds here are very large. For d ≤ 2 there is a much sharper bound
of 1/2 + 1/(2√n) in L. Peng, Sharp Density Bounds for Quadratic
Boolean Edge Rules in Square-Free Hypercubes (2026).
https://gist.github.com/Magicalliuning/cc02be5724b10086e3223bc87fa4ef23

The unrestricted conjecture at https://www.erdosproblems.com/86
is left open.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

/-- Threshold for a set of directions whose biases are all at least
7/N. Arguments are the symmetry cutoff d and the scale N. -/
def limit : ℕ → ℕ → ℕ
  | 0, N => N * (2*N^2 + 1)
  | d+1, N => needed d (N * limit d (2*N) + 1)

variable {V : Type*} [LinearOrder V] [Fintype V] {I : Finset V}
  {a : Rules V} {d N : ℕ}

theorem level_exceptional (pn : 0 < N) (h : Level d I a) (q : SquareFree I (eval I a)) :
    (exceptional N I (eval I a)).card < limit d N := by
  induction d generalizing N I a with
  | zero =>
    have nn : 0 < (N : ℝ) := by exact_mod_cast pn
    have t : 6 < (N : ℝ) * (7 / N) := by rw [mul_div_cancel₀ _ nn.ne']; norm_num
    rw [limit]
    apply side_symmetric_bound h.zero q (eval_blind I a) pn t (filter_subset _ _)
    intro i hi
    exact (div_le_iff₀' nn).mpr (mem_filter.mp hi).2
  | succ d ih =>
    rw [limit]
    by_contra! b
    obtain ⟨J,u,c,r⟩ := descent_set h
      (show exceptional N I (eval I a) ⊆ I from filter_subset _ _) b
    have sub := u.trans (filter_subset _ _)
    exact thin_contradiction sub
      (fun x => ih (by omega) (r x) (square_face sub q x))
      (fun i hi => (mem_filter.mp (u hi)).2) c

theorem level_mass (pn : 0 < N) (h : Level d I a) (q : SquareFree I (eval I a)) :
    (N : ℝ) * (∑ i ∈ I, bias (eval I a) i) ≤ 7 * I.card + (N : ℝ) * limit d N :=
  sum_upper (level_exceptional pn h q)

theorem degree_exceptional (pn : 0 < N) (h : LowDegree d I a)
    (q : SquareFree I (eval I a)) :
    (exceptional N I (eval I a)).card < limit d N :=
  level_exceptional pn h.level q

theorem finite_degree_bound (pn : 0 < N) (h : LowDegree d I a)
    (q : SquareFree I (eval I a)) (n : N * limit d N ≤ I.card) :
    (N : ℝ) * (∑ i ∈ I, bias (eval I a) i) ≤ 8 * I.card := by
  have t : (N : ℝ) * limit d N ≤ I.card := by exact_mod_cast n
  linarith only [level_mass pn h.level q,t]

#print axioms level_exceptional
#print axioms level_mass
#print axioms degree_exceptional
#print axioms finite_degree_bound
end Bounds86
