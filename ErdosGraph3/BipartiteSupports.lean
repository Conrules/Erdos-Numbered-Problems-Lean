import ErdosGraph3.BipartiteHoles

/-!
# Two disjoint supports of size six

In rank at most two every nonzero entry joins two rows whose
supports are disjoint. Each row sum is zero, so the nonzero
counts are even. The energy bound makes each at least six.
-/

noncomputable section
namespace Bounds558.Thirteen
open Matrix Finset
open scoped Classical
open Trace (Projector J)

variable {V H : Type} [Fintype V] [Fintype H] [DecidableEq V]
  {E P B : Matrix V V ℚ} {Y : Matrix H V ℚ}
  {i j k z : V}

namespace Panel
variable (g : Panel B E Y)
include g

theorem count_pairs (i : V) : ∃ n : ℕ, ∑ k, E i k ^ 2 = 2*(n:ℚ) := by
  let S := univ.filter fun k => E i k = 1
  have h (k : V) (_ : k ∈ univ) :
      E i k ^ 2 + E i k = if E i k = 1 then (2:ℚ) else 0 := by
    by_cases e : E i k = 0
    · simp [e]
    rcases g.sign e with f|f <;> norm_num [f]
  have a := sum_congr rfl h
  rw [sum_add_distrib,g.zero,add_zero,← sum_filter,sum_const,nsmul_eq_mul,mul_comm] at a
  exact ⟨#S,a⟩

theorem six_lower (h : E i j ≠ 0) : 6 ≤ ∑ k, E i k ^ 2 := by
  have a := g.min_energy h
  obtain ⟨n,e⟩ := g.count_pairs i
  rw [e] at a ⊢
  have u : (2:ℚ) < n := by linarith only [a]
  have v : 2 < n := by exact_mod_cast u
  have w : (3:ℚ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  linarith only [w]

theorem disjoint (h : E i j ≠ 0) (k : V) : E i k * E j k = 0 := by
  by_cases z : E i k = 0
  · rw [z,zero_mul]
  rw [g.triangle g.rank_two h z,mul_zero]

theorem six (h : E i j ≠ 0) : ∑ k, E i k ^ 2 = 6 := by
  have t (i k : V) : E i k ^ 2 ≤ 1 := by
    by_cases u : E i k = 0
    · norm_num [u]
    exact (g.unit_sq u).le
  have f (k : V) (_ : k ∈ univ) : E i k ^ 2 + E j k ^ 2 ≤ 1 := by
    rcases mul_eq_zero.mp (g.disjoint h k) with e|e
    · simpa [e] using t j k
    · simpa [e] using t i k
  have a := sum_le_sum f
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,g.low] at a
  have u := g.six_lower (show E j i ≠ 0 by rw [g.swap i]; exact h)
  obtain ⟨n,w⟩ := g.count_pairs i
  have e : (n:ℚ) < 4 := by norm_num at a; linarith only [a,u,w]
  have y : n < 4 := by exact_mod_cast e
  have q : (n:ℚ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
  exact le_antisymm (by linarith only [q,w]) (g.six_lower h)

theorem two_row (h : E i j ≠ 0) (k z : V) :
    E i j * E k z = E i k * E j z + E j k * E i z := by
  by_cases e : E i k = 0
  · rw [g.cross g.rank_le e j z,g.swap j k,e,zero_mul,zero_add,mul_comm]
  have v := g.triangle g.rank_two h e
  have f := g.cross g.rank_le v i z
  rw [g.swap i j,g.swap i k] at f
  rw [f,v,zero_mul,add_zero,mul_comm]

end Panel
#print axioms Panel.six
#print axioms Panel.two_row
end Bounds558.Thirteen
