import ErdosGraph3.CubeSparse
import ErdosGraph3.CubeRobust

/-!
# A finite supersaturation theorem for XORs of signed conjunctions

The number of literals in one term can grow up to n−1. There may
also be an admissible background rule and a positive proportion
of arbitrary changes to the resulting graph. The cost of the terms
is controlled by Formula.cutoff.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph
variable {n d m N : ℕ} {A ε : ℝ} {H K : Graph n}

/-- The directional edge rules are an XOR of at most A n^(d+1) signed
conjunctions in total, with an optional background having the local
coefficient symmetry above degree d. The background can be zero. -/
def WithPatterns (d : ℕ) (A : ℝ) (K : Graph n) :=
  ∃ (g : Rules (Fin n)) (T : Formula (Fin n)),
    (∀ J, Fits d J g) ∧ (T.size : ℝ) ≤ A * (n : ℝ)^(d+1) ∧ edgeRule K = g + T.rule

theorem WithPatterns.zero_background {T : Formula (Fin n)}
    (h : edgeRule K = T.rule) (b : (T.size : ℝ) ≤ A * (n : ℝ)^(d+1)) :
    WithPatterns d A K :=
  ⟨0,T,Fits.zero d,b,by rw [zero_add,h]⟩

theorem WithPatterns.high_terms {T : Formula (Fin n)} {a : Rules (Fin n)}
    (z : Level d univ a) (h : edgeRule K = eval univ a + T.rule)
    (b : (T.size : ℝ) ≤ A * (n : ℝ)^(d+1)) : WithPatterns d A K :=
  ⟨_,T,(fun J => z.fits (subset_univ J)),b,h⟩

theorem pattern_squares (pn : 0 < N) (pa : 0 ≤ A) (t : d+1 < m)
    (u : m ≤ n) (v : 2*(d+1) ≤ n) (l : N * limit d N ≤ m)
    (w : Formula.cutoff N m (d+1) A ≤ n)
    (h : H ≤ cube n) (k : K ≤ cube n) (z : WithPatterns d A K)
    (b : 12 * (n : ℝ) ≤ (N : ℝ) * (∑ i, bias (edgeRule H) i))
    (c : penalty N m * edits H K ≤ (n : ℝ) * 2^(n-1)) :
    8 * (squareCount (cube n) : ℝ) ≤
      (m - (1 : ℝ)) * penalty N m * squareCount H := by
  obtain ⟨g,T,a,e,r⟩ := z
  have p := small_edits (show 0 < n by omega) h k c
  rw [r] at p
  have q := T.sparse_charge (N := N) pa t (by rw [Fintype.card_fin]; exact v)
    (by rw [Fintype.card_fin]; exact u) (by rw [Fintype.card_fin]; exact e)
  have s := T.many (edgeRule H) g pn t l (by rw [Fintype.card_fin]; exact u)
    (fun J _ => a J) (by rw [Fintype.card_fin]; exact b)
    (by rw [Fintype.card_fin]; exact p)
    (by rw [Fintype.card_fin]; exact q.trans w)
  rw [Fintype.card_fin] at s
  rw [all_squares,← square_identity,mul_left_comm _ ((2 : ℝ)^n),mul_assoc ((2 : ℝ)^n)]
  exact mul_le_mul_of_nonneg_left s (by positivity)

#print axioms pattern_squares
end Bounds86
