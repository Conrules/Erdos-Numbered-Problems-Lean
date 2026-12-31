import ErdosGraph3.RamseyMeshDrop

/-!
# Comparing normalized values at nearby orders

Only monotonicity of n f(n) and nonnegativity are needed.
-/

noncomputable section
namespace RamseyGaps.Mesh
open Filter Real
open scoped Topology
open scoped Classical

variable {i j k l m n a b d J K : ℕ} {x y u v w z r ε : ℝ}

variable {f : ℕ → ℝ}

structure Rising (f : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 < n → 0 ≤ f n
  weighted : ∀ n m, 0 < n → n ≤ m → f n * n ≤ f m * m

lemma Rising.compare (h : Rising f) (a : 0 < n) (l : n ≤ m)
    (g : (m:ℝ) < z*n) : f n ≤ z*f m := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr a : 0 < (n:ℝ))
  linarith only [h.weighted n m a l,
    mul_le_mul_of_nonneg_left g.le (h.nonneg m (a.trans_le l))]

lemma room (p : 0 < ε) (r : ℝ) :
    ∃ z : ℝ, 1 < z ∧ z*(r-ε) < r - 2*(ε/4) ∧ z*(r+ε/4)+ε/4 < r+ε := by
  have a : ContinuousAt (fun z => z*(r-ε)) (1:ℝ) := by fun_prop
  have b : ContinuousAt (fun z => z*(r+ε/4)+ε/4) (1:ℝ) := by fun_prop
  have l : ∀ᶠ z in 𝓝[>] (1:ℝ), z*(r-ε) < r - 2*(ε/4) :=
    (a.tendsto.eventually (gt_mem_nhds (by linarith : 1*(r-ε) < r-2*(ε/4)))).filter_mono
      nhdsWithin_le_nhds
  have g : ∀ᶠ z in 𝓝[>] (1:ℝ), z*(r+ε/4)+ε/4 < r+ε :=
    (b.tendsto.eventually
      (gt_mem_nhds (by linarith : 1*(r+ε/4)+ε/4 < r+ε))).filter_mono nhdsWithin_le_nhds
  exact (eventually_mem_nhdsWithin.and (l.and g)).exists
#print axioms Rising.compare
#print axioms room
end RamseyGaps.Mesh
