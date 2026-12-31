import ErdosGraph3.BalancedGeneral

/-!
# A common criterion for Erdős 714 and 1158

Lower coefficients arbitrarily close to 1/2 give the graph
conjecture, the box estimate at uniformity two and a limiting
coefficient once combined with the upper bound.
-/

noncomputable section
namespace Bounds714
open Finset SimpleGraph Filter Bounds1158 Bounds567.Packing
open scoped Classical

variable {n r t s k q : ℕ} {H : Finset (Finset (Fin n))}
  {G : SimpleGraph (Fin n)} {ε c x : ℝ}

open scoped Topology

def Sharp (r : ℕ) := ∀ ⦃c : ℝ⦄, c < 1/2 → ∀ᶠ n : ℕ in atTop,
    c * (n:ℝ)^((2:ℝ) - 1/r) ≤ (exPair n r : ℝ)

theorem Sharp.erdos_714 (h : Sharp r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^((2:ℝ) - 1/(r:ℝ)) ≤ (exPair n r:ℝ) :=
  ⟨1/3,by norm_num,h (by norm_num)⟩

theorem upper (p : 2 ≤ r) (i : 1/2 < c) :
    ∀ᶠ n : ℕ in atTop, (exPair n r:ℝ) ≤ c*(n:ℝ)^((2:ℝ)-1/(r:ℝ)) := by
  filter_upwards [uniform_upper p (by linarith : 0 < 2*c-1)] with n j
  have l := j 2 le_rfl
  rw [equivalent,target_pair,Nat.factorial_two,Nat.cast_ofNat] at l
  unfold exPair
  linarith only [l]

theorem Sharp.limit (p : 2 ≤ r) (h : Sharp r) :
    Tendsto (fun n : ℕ => (exPair n r:ℝ)/(n:ℝ)^((2:ℝ)-1/(r:ℝ))) atTop (𝓝 (1/2)) := by
  apply tendsto_order.2
  constructor
  · intro c i
    obtain ⟨d,u,w⟩ := exists_between i
    filter_upwards [h w,eventually_gt_atTop 0] with n l b
    exact u.trans_le ((le_div_iff₀ (by positivity)).mpr l)
  · intro c i
    obtain ⟨d,u,w⟩ := exists_between i
    filter_upwards [upper p u,eventually_gt_atTop 0] with n l b
    exact lt_of_le_of_lt ((div_le_iff₀ (by positivity)).mpr l) w

theorem Sharp.erdos_1158 (h : Sharp r) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(target 2 r - ε) ≤ (boxNumber n 2 r:ℝ) := by
  have y : Tendsto (fun n : ℕ => (n:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop e).comp tendsto_natCast_atTop_atTop
  filter_upwards [h (by norm_num : (1:ℝ)/3 < 1/2),eventually_gt_atTop 0,
    y.eventually (eventually_ge_atTop 3)] with n b u l
  rw [target_pair,equivalent,Real.rpow_sub (by positivity)]
  refine le_trans ?_ b
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left l
    (by positivity : 0 ≤ (n:ℝ)^((2:ℝ)-1/r))]

#print axioms Sharp.erdos_714
#print axioms upper
#print axioms Sharp.limit
#print axioms Sharp.erdos_1158
end Bounds714
