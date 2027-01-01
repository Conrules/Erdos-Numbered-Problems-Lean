import ErdosGraph3.TriangleGapsCount

/-!
# An exceptional set of density zero

Any set along which the normalized gap tends to infinity
has natural density zero. The proof uses the full initial
segments, including the indices before the cutoff.
-/

noncomputable section
namespace Bounds544
open Finset Real Filter RamseyGaps
open scoped Classical
open scoped Topology

variable {k l m n r a b d N M : ℕ} {c h t x y ε : ℝ} {A : Finset ℕ}

def DensityZero (E : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => (#((range n).filter (fun k => k ∈ E)):ℝ) / n) atTop (𝓝 0)

theorem exceptional {E : Set ℕ} (h : ∀ t : ℝ, ∀ᶠ k in atTop, k ∈ E → t ≤ cost k) :
    DensityZero E := by
  apply tendsto_order.2
  constructor
  · intro a v
    exact Eventually.of_forall fun n => lt_of_lt_of_le v (by positivity)
  intro ε e
  obtain ⟨m,p⟩ := eventually_atTop.1 (h (4/ε))
  let M := max m 2
  obtain ⟨a,w⟩ := exists_nat_gt (2*(M:ℝ)/ε)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop a] with n q z
  have u : 2*(M:ℝ) < n*ε :=
    (div_lt_iff₀ e).mp (lt_of_lt_of_le w (by exact_mod_cast z))
  have r := part (h := 4/ε) q (le_max_right m 2)
    (filter_subset (fun k => k ∈ E) (range n))
    (fun k j b => p k ((le_max_left _ _).trans b) (mem_filter.mp j).2) (by positivity)
  have v : 0 < n := by omega
  refine (div_lt_iff₀ (by positivity)).mpr (lt_of_le_of_lt r ?_)
  change (M:ℝ)+2*n/(4/ε) < ε*n
  rw [div_div_eq_mul_div]
  linarith only [u]

lemma L_grows : Tendsto L atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (a+1),eventually_ge_atTop 1] with k u p
  change a+1 ≤ log (k:ℝ) at u
  have t : 0 < k := by omega
  exact le_sub_iff_add_le.mpr (u.trans (log_le_log (by positivity) (by linarith)))

#print axioms exceptional
#print axioms L_grows
end Bounds544
