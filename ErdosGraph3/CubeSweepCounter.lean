import ErdosGraph3.CubeSweepSides

/-!
# A clipped count of right hits

Let M count earlier directions offering a hit to the right. Use
min(1,M/t) as the left weight. The complementary weight only
charges the first few right hits. A truncated square potential
bounds their cumulative charge without any integer rounding.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Sweep

variable {V : Type*} [LinearOrder V] {I B C x : Finset V}
  {f : Rules V} {i j a b : V}

variable {t : ℝ}

def hits (I : Finset V) (f : Rules V) (B x : Finset V) :=
  ∑ i ∈ B, right I f i x

def ramp (I : Finset V) (f : Rules V) (t : ℝ) (B x : Finset V) :=
  min 1 (hits I f B x / t)

theorem ramp_rising (I : Finset V) (f : Rules V) (ht : 0 < t) :
    Rising (ramp I f t) := by
  constructor
  · intro B x
    exact ⟨le_min zero_le_one (div_nonneg (sum_nonneg fun _ _ => ind_nn _) ht.le),
      min_le_left _ _⟩
  · intro B i ni x
    unfold ramp hits
    rw [sum_insert ni]
    exact min_le_min le_rfl (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (ind_nn _)) ht.le)

def stock (t z : ℝ) := max (t+1/2-z) 0 ^ 2

theorem stock_step (ht : 0 < t) (z : ℝ) :
    2*t*(1-min 1 (z/t)) ≤ stock t z - stock t (1+z) := by
  rcases le_total z t with h|h
  · rw [min_eq_right ((div_le_one ht).mpr h)]
    have a : 2*t*(1-z/t) = 2*(t-z) := by
      rw [mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ ht.ne']
    rw [a,stock,max_eq_left (by linarith only [h] : 0 ≤ t+1/2-z),stock]
    rcases le_total 0 (t+1/2-(1+z)) with u|u
    · rw [max_eq_left u]
      linarith
    · rw [max_eq_right u]
      linarith only [sq_nonneg (t-z-1/2)]
  rw [min_eq_left ((one_le_div ht).mpr h),sub_self,mul_zero,
    stock,stock,max_eq_right (by linarith only [h] : t+1/2-(1+z) ≤ 0),zero_pow (by decide : 2 ≠ 0),
    sub_zero]
  exact sq_nonneg _

theorem right_bound (I : Finset V) (f : Rules V) (ht : 0 < t) (x : Finset V) :
    2*t*(∑ i ∈ I, (1-ramp I f t (pre I i) x)*right I f i x) ≤ (t+1/2)^2 := by
  let F (B : Finset V) := -stock t (hits I f B x)
  let g (B : Finset V) (i : V) := 2*t*((1-ramp I f t B x)*right I f i x)
  have d (B : Finset V) (i : V) (ni : i ∉ B) : g B i ≤ F (insert i B) - F B := by
    have e : hits I f (insert i B) x = right I f i x + hits I f B x :=
      sum_insert ni
    simp only [F,g,e,neg_sub_neg]
    by_cases a : offers f i (post I i) x
    · rw [right,ind,if_pos a,mul_one]
      exact stock_step ht _
    simp [right,ind,a]
  have b : stock t (hits I f ∅ x) = (t+1/2)^2 := by
    simp only [hits,sum_empty,stock,sub_zero,max_eq_left (show 0 ≤ t + 1/2 by positivity)]
  rw [mul_sum]
  refine (path F g d I).trans ?_
  unfold F
  rw [b,neg_sub_neg]
  exact sub_le_self _ (sq_nonneg _)

theorem ramp_later (h : SideSymmetric I f) (hi : i ∈ I) (t : ℝ) :
    Fixed (insert i (post I i)) (ramp I f t (pre I i)) := by
  intro x y e
  unfold ramp hits
  have m (k : V) (hk : k ∈ pre I i) : insert i (post I i) ⊆ post I k := by
    have l := (mem_pre.mp hk).2
    exact insert_subset (mem_post.mpr ⟨hi,l⟩) (fun _ u =>
      mem_post.mpr ⟨(mem_post.mp u).1,l.trans (mem_post.mp u).2⟩)
  rw [sum_congr rfl (fun k hk => right_later h (mem_pre.mp hk).1 (m k hk) x y e)]

theorem avg_later [Fintype V] (h : SideSymmetric I f) (hi : i ∈ I) (t : ℝ) :
    Fixed (insert i (post I i)) (avg (ramp I f t) (pre I i)) := by
  refine orbit_cross ?_ (ramp_later h hi t)
  simp [disjoint_insert_right,pre_post]

end Sweep

#print axioms Sweep.ramp_rising
#print axioms Sweep.stock_step
#print axioms Sweep.right_bound
#print axioms Sweep.avg_later
end Bounds86
