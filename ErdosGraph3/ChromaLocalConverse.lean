import ErdosGraph3.ChromaLocalTwice

/-!
# A converse for graphs of small Ramsey number

If R(G) does not exceed a fixed multiple of K times
2^(K/2), the clique deficit is bounded under either of
the size restrictions. This gives a relative lower bound.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

theorem bounded_gap (a : ℝ) :
    ∃ d : ℕ, ∀ᶠ K : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (K:ℕ∞) ≤ G.chromaticNumber → eligible G K 4 →
      (diagonalGraphRamsey G:ℝ) ≤ a*K*2^((K:ℝ)/2) → K ≤ G.cliqueNum+d := by
  have y : 0 < √2 / exp 1 := by positivity
  let c := √2 / exp 1 / 2
  have u : 0 < c := half_pos y
  obtain ⟨m,h⟩ := pow_unbounded_of_one_lt (a/c) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ u] at h
  refine ⟨2*m,?_⟩
  have z : ∀ᶠ K : ℕ in atTop, ((2*m:ℕ):ℝ) ≤ log K :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [shift u (half_lt_self y) zero_le_one,z,eventually_ge_atTop 1] with
    K j b l V _ G i w t
  by_contra! r
  have q := j V G i (show eligible G K (1+3) by norm_num;exact w)
    (2*m) (by linarith only [b]) (Or.inr ⟨by omega,by omega⟩)
  rw [Nat.cast_mul,Nat.cast_ofNat,show ((K:ℝ)+2*m)/2 = K/2+m by ring,
    rpow_add (by norm_num : (0:ℝ) < 2),rpow_natCast] at q
  have x := mul_lt_mul_of_pos_right h
    (show 0 < (K:ℝ)*2^((K:ℝ)/2) by have : 0 < K := l;positivity)
  linarith only [x,q,t]

theorem erdos_87_relative (a : ℝ) :
    ∃ c > (0:ℝ), ∀ᶠ K : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.chromaticNumber = (K:ℕ∞) → eligible G K 4 →
      (diagonalGraphRamsey G:ℝ) ≤ a*K*2^((K:ℝ)/2) →
      (diagonalGraphRamsey G:ℝ) > c * diag K := by
  obtain ⟨d,j⟩ := bounded_gap a
  refine ⟨(23/576)^d/2,by positivity,?_⟩
  filter_upwards [j,eventually_ge_atTop 1] with K f l V _ G h w t
  have y := price (nonempty_clique h l) (f V G h.ge w t)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (half_lt_self (by positivity))
    (Nat.cast_pos.mpr (l.trans (trivial_size l)))) y

#print axioms bounded_gap
#print axioms erdos_87_relative
end Bounds87.Dense
