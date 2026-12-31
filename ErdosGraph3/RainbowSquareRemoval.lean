import ErdosGraph3.RainbowSquareTriangles
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# Repeated incidences are sparse, uniformly in the palette

The removal lemma bounds their number by o(n²).
The palette itself need not be finite. We give a
sufficient inequality involving Mathlib's explicit
triangle removal constant.
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

variable {V K : Type*} {G : SimpleGraph V} {c : V → V → K}
  {a b d x y z w : V} {i j : K} {n : ℕ}

variable [Fintype V]

open SimpleGraph.TripartiteFromTriangles Filter

theorem bad_bound (r : Rainbow G c) {ε : ℝ}
    (large : 1 < 27 * triangleRemovalBound (ε/9) * Fintype.card V) :
    (#(bad G c) : ℝ) ≤ ε * (Fintype.card V : ℝ)^2 := by
  have pos : 0 < (Fintype.card V : ℝ) := by
    by_contra! a
    have e := le_antisymm a (Nat.cast_nonneg _)
    rw [e,mul_zero] at large
    exact (not_lt.mpr zero_le_one) large
  by_contra! t
  have a : ε/9 * (((Fintype.card V + Fintype.card V + Fintype.card V)^2 : ℕ) : ℝ) ≤
      #(triples G c) := by
    rw [size_triples]
    push_cast
    linarith only [t]
  have := disjoint_triangles r
  have := no_accidental r
  have b := (farFromTriangleFree (triples G c) a).le_card_cliqueFinset
  rw [card_triangles,size_triples,Fintype.card_sum,Fintype.card_sum] at b
  have s : (#(bad G c) : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
    have k := (bad G c).card_le_univ
    rw [Fintype.card_prod,← sq] at k
    exact_mod_cast k
  push_cast at b
  linarith only [b,s,mul_lt_mul_of_pos_right large (pow_pos pos 2)]

lemma removal_size {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 < 27 * triangleRemovalBound (ε/9) * n := by
  have p : 0 < 27 * triangleRemovalBound (ε/9) := by positivity
  obtain ⟨t,e⟩ := exists_nat_gt ((1:ℝ) / (27 * triangleRemovalBound (ε/9)))
  filter_upwards [eventually_ge_atTop t] with n hn
  rw [mul_comm]
  exact (div_lt_iff₀ p).mp (e.trans_le (Nat.cast_le.mpr hn))

#print axioms bad_bound
#print axioms removal_size
end Bounds810
