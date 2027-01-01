import ErdosGraph3.ChromaInterpolateNineteen

/-!
# Erdős 87 with an edge or order threshold

The short-core theorem applies when the total number of
edges is at most nine tenths of (K−1)² or when a subgraph
on at most 14(K−1)/9 vertices already needs K colours.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

lemma nine_tenths [Fintype V] (p : 180 ≤ k) (h : Critical G S k)
    (w : 10*#G.edgeFinset ≤ 9*k^2) : 9*#S ≤ 14*k := by
  have z : (180:ℝ) ≤ k := by exact_mod_cast p
  have i : 10*(#G.edgeFinset:ℝ) ≤ 9*(k:ℝ)^2 := by exact_mod_cast w
  have r := save h (show (0:ℝ) < 4/9*k by linarith)
    (by linarith only [i,mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α := ℝ) k)])
  have t : 9*(#S:ℝ) ≤ 14*k := by linarith only [r]
  exact_mod_cast t

theorem erdos_87_nineteen (u : 0 < c) (g : c < √2 / exp 1) :
    ∀ᶠ K : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.chromaticNumber = (K:ℕ∞) →
      (9*Fintype.card V ≤ 14*(K-1) ∨ 10*#G.edgeFinset ≤ 9*(K-1)^2 ∨
       ∃ S : Finset V, ¬ Bounds627.Paint G S (K-1) ∧ 9*#S ≤ 14*(K-1)) →
      (diag K:ℝ)*(c*K*2^((K:ℝ)/2))^18 < (diagonalGraphRamsey G:ℝ)^19 := by
  obtain ⟨N,q⟩ := eventually_atTop.1 (nineteen u g)
  filter_upwards [eventually_ge_atTop (N+1),eventually_ge_atTop 181] with K l p V _ G w r
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have a := q k (by omega) V G
  rw [Nat.succ_sub_one] at r
  obtain ⟨S,h⟩ := critical w
  rcases r with r|r|⟨T,j,v⟩
  · exact a S w h (by have := card_le_univ S;omega)
  · exact a S w h (nine_tenths (by omega) h r)
  obtain ⟨B,i,t⟩ := Stable.critical_subset j
  exact a B w t (by have := card_le_card i;omega)

#print axioms nine_tenths
#print axioms erdos_87_nineteen
end Bounds87.Dense
