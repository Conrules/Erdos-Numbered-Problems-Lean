import ErdosGraph3.SplitMomentPath

/-!
# Separate cutoffs for triple and pair estimates

Only paths with at most (40 D / θ)^4 edge copies need the
more precise estimate. Here D is a logarithmic loss when the
triple factors are discarded. The larger bound L enters only
the ordinary mass estimate with that extra loss.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

variable {S : Type} [Fintype S] {w : S → ℝ}
  {M L E δ θ : ℝ}

namespace Net

variable {N : Net S}

variable {D : ℝ}

def Precise (N : Net S) (w : S → ℝ) (D δ θ : ℝ) :=
  ∀ u : List Bool, (2:ℝ)^u.length ≤ (40*D/θ)^4 →
    (N.copy u).mass w ≤ exp (2^u.length*δ + θ/20)

def Coarse (N : Net S) (w : S → ℝ) (L D δ θ : ℝ) :=
  ∀ u : List Bool, (2:ℝ)^u.length ≤ (1+14*L/θ)^4 →
    (N.copy u).mass w ≤ exp (2^u.length*(δ+D) + θ/40)

theorem large_gain {j : ℕ} (t : 0 < θ) (g : (40*D/θ)^4 < (2:ℝ)^j) :
    2^j * D + θ/40 ≤ (12/5)^j*θ/20 := by
  have h : 40*D/θ ≤ (6/5)^j := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    exact g.le.trans (four j)
  have m := mul_le_mul_of_nonneg_left ((div_le_iff₀ t).mp h) (by positivity : 0 ≤ (2:ℝ)^j)
  have s : (2:ℝ)^j * (6/5)^j = (12/5)^j := by rw [← mul_pow]; norm_num
  have c := mul_le_mul_of_nonneg_right
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 12/5) (n := j)) t.le
  rw [← mul_assoc _ ((6/5)^j),s] at m
  linarith only [m,c]

theorem to_paths {n : ℕ} (t : 0 < θ) (k : (2:ℝ)^n ≤ (1+14*L/θ)^4)
    (a : Precise N w D δ θ) (b : Coarse N w L D δ θ) : N.paths w δ θ n := by
  intro u h
  rcases le_or_gt ((2:ℝ)^u.length) ((40*D/θ)^4) with f|f
  · apply (a u f).trans
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 12/5) (n := u.length)) t.le]
  apply (b u ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.le).trans k)).trans
  exact exp_le_exp.mpr (by linarith only [large_gain t f])

theorem estimate (u : ∀ s, 0 ≤ w s) (v : ∑ s, w s ≤ exp L) (p : Cap N L)
    (t : 0 < θ) (f : 0 ≤ δ)
    (a : Precise N w D δ θ) (b : Coarse N w L D δ θ) :
    N.total w ≤ exp (3*δ+θ) := by
  obtain ⟨n,j,k⟩ := reach t p.pos
  exact descend u v p f t.le j (tests_of_paths (to_paths t k a b))

end Net

#print axioms Net.large_gain
#print axioms Net.to_paths
#print axioms Net.estimate
end Bounds562.Cubic
