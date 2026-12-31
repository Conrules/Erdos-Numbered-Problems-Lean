import ErdosGraph3.RatioScaleBase
import ErdosGraph3.RamseyMeshRamsey

/-!
# Erdős 627 and the product Ramsey exponent

The convergence criterion follows from the endpoint identities
of A. Henriksson, Zenodo 24751919, Section 3, as described at
https://itsdavis.com/solved-conjectures/results/erdos-77-ramsey-limit/audit/ .
Here the proof uses comparisons at two different auxiliary orders.
The dilation criterion then gives another equivalent formulation.
-/

noncomputable section
namespace Bounds627.Scale
open Finset Real Filter Bounds627
open scoped Topology
open scoped Classical

variable {k m n i j : ℕ} {a b r s t w x y z ε : ℝ}

open RamseyGaps.Mesh

lemma normalized_nn (n : ℕ) : 0 ≤ normalized n :=
  div_nonneg (ratio_nn n) (div_nonneg (by positivity) (sq_nonneg _))

lemma log_limit_nn (t : Tendsto (RamseyGaps.Mesh.slope P) atTop (𝓝 r)) : 0 ≤ r :=
  ge_of_tendsto t (Eventually.of_forall fun _ => div_nonneg
    (log_natCast_nonneg _) (by positivity))

theorem existence :
    (∃ L : ℝ, Tendsto (fun n : ℕ =>
      maxChromaticCliqueRatio n / ((n:ℝ) / Real.logb 2 n ^ 2)) atTop (𝓝 L)) ↔
    ∃ r : ℝ, Tendsto (fun k : ℕ => log (P k) / k) atTop (𝓝 r) := by
  constructor
  · rintro ⟨L,t⟩
    have j : 0 ≤ L := ge_of_tendsto t (Eventually.of_forall normalized_nn)
    have s : 0 ≤ L * (log 2)^2 := mul_nonneg j (sq_nonneg _)
    refine ⟨_,(threshold_iff (Real.sqrt_nonneg (L*(log 2)^2))).mp ?_⟩
    rw [Real.sq_sqrt s]
    exact base_change.mp t
  rintro ⟨r,t⟩
  exact ⟨_,(fixed (log_limit_nn t)).mpr t⟩

theorem dyadic (a : 0 ≤ r) :
    Tendsto normalized atTop (𝓝 ((r/log 2)^2)) ↔
      Dyadic (RamseyGaps.Mesh.slope P) r ∧ NoDrop (RamseyGaps.Mesh.slope P) :=
  (fixed a).trans (criterion (rising dual))
#print axioms log_limit_nn
#print axioms existence
#print axioms dyadic
end Bounds627.Scale
