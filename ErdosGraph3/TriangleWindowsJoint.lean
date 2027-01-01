import ErdosGraph3.TriangleWindowsProfile

/-!
# Both limits on the same set of indices

As k tends to infinity inside jointSet, the gap tends to
infinity and the gap divided by k tends to zero.
-/

noncomputable section
namespace Bounds544
open Finset Real Filter RamseyGaps
open scoped Classical
open Asymptotics
open scoped Filter

variable {k l m n r a b d N M : ℕ} {c h t x y ε : ℝ} {A : Finset ℕ}

lemma thirds : Tendsto (fun k : ℕ => depth (k/3)) atTop atTop := by
  refine depth_grows.comp (f := fun k : ℕ => k/3) (tendsto_atTop.2 fun b => ?_)
  filter_upwards [eventually_ge_atTop (3*b)] with k p
  omega

theorem increasing_gaps : Tendsto gap (atTop ⊓ 𝓟 jointSet) atTop := by
  refine tendsto_atTop.2 fun a => ?_
  rw [eventually_inf_principal]
  obtain ⟨l,w⟩ := eventually_atTop.1 (unbounded.eventually_ge_atTop a)
  filter_upwards [thirds.eventually_ge_atTop l] with k p v
  obtain ⟨d,i,t,_⟩ := v
  exact (w d (p.trans i)).trans t

theorem sublinear : gap =o[atTop ⊓ 𝓟 jointSet] (fun k : ℕ => (k:ℝ)) := by
  rw [isLittleO_iff]
  intro ε e
  rw [eventually_inf_principal]
  obtain ⟨l,r⟩ := exists_nat_ge (1/ε)
  filter_upwards [thirds.eventually_ge_atTop l,eventually_ge_atTop 1] with k p m v
  obtain ⟨d,i,_,t⟩ := v
  have u := (div_le_iff₀ e).mp (r.trans
    (show (l:ℝ) ≤ d by exact_mod_cast p.trans i))
  rw [Real.norm_of_nonneg (gap_nonneg m),Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ gap k * (d * ε) := le_mul_of_one_le_right (gap_nonneg m) u
    _ ≤ _ := by
      rw [← mul_assoc,mul_comm ε]
      exact mul_le_mul_of_nonneg_right t e.le

#print axioms thirds
#print axioms increasing_gaps
#print axioms sublinear
end Bounds544
