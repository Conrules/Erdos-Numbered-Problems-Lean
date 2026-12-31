import ErdosGraph3.RamseyDropsCorrection

/-!
# Two one-sided tests that suffice for diagonal convergence

The doubling estimate is needed only at powers of two. The
tripling test may have exceptional sets of natural density zero.
Both estimates are hypotheses, not unconditional Ramsey inequalities.
-/

noncomputable section
namespace RamseyGaps.Drops
open Finset Real Filter RamseyGaps.Inverse RamseyGaps.Mesh
open scoped Topology
open scoped Classical

variable {i j k l m n a b d J K : ℕ} {x y u v w z r ε : ℝ}

theorem sufficiency {e : ℕ → ℝ} (h : rare) (s : Summable e)
    (b : ∀ᶠ k : ℕ in atTop, 2*L (2^k) ≤ L (2^(k+1)) + 2^(k+1)*e k) :
    ∃ t : ℝ, Tendsto (fun n : ℕ => (diag n:ℝ) ^ (1/(n:ℝ))) atTop (𝓝 t) := by
  apply existence.mpr
  refine ⟨corrected (f := fun k => slope diag (2^k)) (fun _ => bounded (by positivity)) s ?_,h⟩
  filter_upwards [b] with k i
  change L (2^k) / ((2^k:ℕ):ℝ) ≤ L (2^(k+1)) / ((2^(k+1):ℕ):ℝ) + e k
  push_cast
  rw [pow_succ (2:ℝ) k] at i ⊢
  field_simp
  linarith only [i]

theorem geometric (h : rare) (p : 0 ≤ x) (u : x < 2)
    (b : ∀ᶠ k : ℕ in atTop, 2*L (2^k) ≤ L (2^(k+1)) + w*x^k) :
    ∃ t : ℝ, Tendsto (fun n : ℕ => (diag n:ℝ) ^ (1/(n:ℝ))) atTop (𝓝 t) := by
  have g : Summable (fun k : ℕ => (w/2)*(x/2)^k) :=
    (summable_geometric_of_lt_one (by positivity : 0 ≤ x/2)
      (by linarith)).mul_left _
  apply sufficiency h g
  filter_upwards [b] with k i
  rw [show (2:ℝ)^(k+1)*(w/2*(x/2)^k) = w*x^k by
    rw [pow_succ,div_pow]
    field_simp]
  exact i
#print axioms sufficiency
#print axioms geometric
end RamseyGaps.Drops
