import ErdosGraph3.LineGraph
import ErdosGraph3.LineChain
import Mathlib.Tactic.FieldSimp

/-!
# A stationary simple random walk including isolated vertices

The probability mass of a vertex is its degree divided by twice
the number of edges. Give isolated vertices mass zero. When
evaluating a density at an isolated vertex use a fixed active
vertex instead. This keeps every row normalized.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

open SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def deg (G : SimpleGraph V) (x : V) : ℝ := (G.neighborSet x).ncard
def vol (G : SimpleGraph V) : ℝ := 2*(G.edgeSet.ncard : ℝ)

theorem deg_eq (x : V) : deg G x = (G.degree x : ℝ) := by
  rw [deg,Set.ncard_eq_toFinset_card',← G.neighborFinset_def,G.card_neighborFinset_eq_degree]

theorem mass_total : ∑ x, deg G x = vol G := by
  simp_rw [deg_eq]
  rw [← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,vol,
      Set.ncard_eq_toFinset_card',Nat.cast_mul,Nat.cast_ofNat]
  rfl

theorem deg_nonneg (x : V) : 0 ≤ deg G x := by
  rw [deg_eq]
  positivity

theorem deg_pos {x y : V} (h : G.Adj x y) : 0 < deg G x := by
  rw [deg_eq]
  exact Nat.cast_pos.mpr h.degree_pos_left

structure Root (G : SimpleGraph V) where
  base : V
  active : 0 < deg G base
  nz : 0 < vol G

theorem root_of_vol (h : 0 < vol G) : Nonempty (Root G) := by
  have pos : ∃ x, 0 < deg G x := by
    by_contra! bad
    have t := sum_nonpos (s := univ) fun x _ => bad x
    rw [mass_total] at t
    exact h.not_ge t
  obtain ⟨x,hx⟩ := pos
  exact ⟨⟨x,hx,h⟩⟩

namespace Root
variable {G} (r : Root G)

def home (x : V) : V := if 0 < deg G x then x else r.base

theorem stays {x y : V} (h : G.Adj x y) : r.home x = x :=
  if_pos (deg_pos G h)

omit [Fintype V] in
theorem live (x : V) : 0 < deg G (r.home x) := by
  unfold home
  split
  · assumption
  exact r.active

def law : Law V where
  mass x := deg G x / vol G
  nn x := div_nonneg (deg_nonneg G x) r.nz.le
  total := by
    simp only [div_eq_mul_inv,← sum_mul,mass_total]
    exact mul_inv_cancel₀ r.nz.ne'

def transition (x y : V) :=
  if G.Adj (r.home x) (r.home y) then vol G / (deg G (r.home x) * deg G (r.home y)) else 0

omit [Fintype V] in
theorem trans_sym (x y : V) : r.transition x y = r.transition y x := by
  simp only [transition,G.adj_comm (u := r.home x) (v := r.home y),
    mul_comm (deg G (r.home x))]

omit [Fintype V] in
theorem trans_nonneg (x y : V) : 0 ≤ r.transition x y := by
  unfold transition
  split
  · exact div_nonneg r.nz.le (mul_nonneg (r.live _).le (r.live _).le)
  exact le_rfl

omit [Fintype V] in
theorem trans_adj {x y : V} (h : 0 < r.transition x y) : G.Adj (r.home x) (r.home y) := by
  unfold transition at h
  split at h
  · assumption
  exact (lt_irrefl _ h).elim

theorem row_weight (x y : V) : r.law.mass y * r.transition x y =
    if G.Adj (r.home x) y then 1 / deg G (r.home x) else 0 := by
  by_cases hy : 0 < deg G y
  · have e : r.home y = y := if_pos hy
    change deg G y / vol G * r.transition x y = _
    rw [transition,e]
    split
    · have := r.nz
      have := r.live x
      field_simp
    exact mul_zero _
  have ne : ¬G.Adj (r.home x) y := fun h => hy (deg_pos G h.symm)
  have eq : deg G y = 0 := le_antisymm (le_of_not_gt hy) (deg_nonneg G y)
  change deg G y / vol G * r.transition x y = _
  rw [if_neg ne,eq,zero_div,zero_mul]

theorem trans_row (x : V) : r.law.E (r.transition x) = 1 := by
  unfold Law.E
  simp_rw [r.row_weight]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have eq : univ.filter (fun y => G.Adj (r.home x) y) = G.neighborFinset (r.home x) := by
    ext y
    simp
  rw [eq,G.card_neighborFinset_eq_degree,← deg_eq,one_div,mul_inv_cancel₀ (r.live x).ne']

def walk : Chain V where
  a := r.law
  w := r.transition
  nn := r.trans_nonneg
  sym := r.trans_sym
  row := r.trans_row

end Root

#print axioms mass_total
#print axioms Root.trans_row
end Bounds934
