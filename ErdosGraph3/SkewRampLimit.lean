import ErdosGraph3.SkewRampScale

/-!
# A lower estimate near density one half

For α > 1/6, take the maximum imbalance arbitrarily close to
3(1−2α)/2 from above.
-/

noncomputable section
namespace Bounds563.Ramp
open Finset Filter Real Bounds563 Bounds563.Taylor Bounds563.Profile
open scoped Classical

variable {n m r t k j : ℕ} {α β c d p q u v x y z a b : ℝ}

open scoped Topology

lemma relaxed (p : 0 < x) (b : x < 1) (d : 3*(1-2*α) < 2*x)
    (u : 0 < c) (h : c * charge x < 1) : below α c := by
  obtain ⟨m,q,v⟩ := fit d p
  obtain ⟨f,g⟩ := bounds p b q
  refine closed f (by rw [length];exact v) u ?_
  rw [length]
  have r : 0 < (m:ℝ) := Nat.cast_pos.mpr q
  linarith only [mul_le_mul_of_nonneg_left g u.le,mul_lt_mul_of_pos_left h r]

theorem lower (a : 1/6 < α) (b : α < 1/2)
    (p : 0 < c) (h : c * charge (3*(1-2*α)/2) < 1) :
    ∀ᶠ n : ℕ in atTop, c * log n < (F n α:ℝ) := by
  let x := 3*(1-2*α)/2
  have r : 0 < x := by unfold x;linarith
  have l : x < 1 := by unfold x;linarith
  have q := square r.le l
  have k : ContinuousAt (fun y => c * charge y) x := by
    unfold charge
    fun_prop (disch := exact q.ne')
  have f : ∀ᶠ y in 𝓝[>] x, c * charge y < 1 :=
    (k.tendsto.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have w : ∀ᶠ y in 𝓝[>] x, y < 1 :=
    (show ∀ᶠ y in 𝓝 x, y < 1 from gt_mem_nhds l).filter_mono nhdsWithin_le_nhds
  obtain ⟨y,⟨i,j⟩,v⟩ := ((f.and w).and eventually_mem_nhdsWithin).exists
  change x < y at v
  exact relaxed (r.trans v) j (by unfold x at v;linarith) p i
#print axioms relaxed
#print axioms lower
end Bounds563.Ramp
