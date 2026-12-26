import ErdosGraph3.RadoCriterion

/-!
# An explicit logarithmic base valid for every tournament size

Take L = log n and y = 2n/L^3. The factor 2 keeps y at least one
even near the minimum of exp(L)/L^3. The constant in the base is
the same as for transitive triangles. All logarithms are natural.
-/

noncomputable section
namespace Bounds112
open Real HardCore

namespace Uniform

def den (x : ℝ) := 1 + log 2 + log x - 3*log (log x)
def num (s x : ℝ) := s + (6+2*s)/log x
def growth (s x : ℝ) := 1 + x * num s x / den x

theorem log_three : log 3 ≤ 7/6 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  apply le_trans _ (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7/6 by norm_num) 4)
  norm_num [Finset.sum_range_succ,Nat.factorial]

variable {x s : ℝ}

theorem den_eq (hx : 0 < x) (hl : 1 ≤ log x) :
    den x = 1 + log (2*x/(log x)^3) := by
  have p : 0 < log x := by linarith
  rw [den,log_div (by positivity) (by positivity),log_mul (by norm_num) hx.ne',log_pow]
  push_cast
  ring

theorem den_bounds (hl : 1 ≤ log x) : 1 ≤ den x ∧ den x ≤ 3*log x := by
  have p : 0 < log x := by linarith
  have a := log_le_sub_one_of_pos (show 0 < log x / 3 by positivity)
  rw [log_div p.ne' (by norm_num)] at a
  have b := log_one_add_lower (show (0 : ℝ) ≤ 1 by norm_num)
  norm_num at b
  have c := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  unfold den
  constructor
  · linarith only [log_three,a,b]
  · linarith only [hl,c,log_nonneg hl]

theorem growth_large (hx : 0 < x) (hl : 1 ≤ log x) (hs : 3 ≤ s) :
    1 ≤ growth s x ∧ x ≤ growth s x * log x := by
  obtain ⟨l,h⟩ := den_bounds hl
  have e : 0 < den x := by linarith
  have p : 0 < log x := by linarith
  have v : 3 ≤ num s x := hs.trans (le_add_of_nonneg_right (by
    have : 0 ≤ s := by linarith
    positivity))
  have w : 0 ≤ num s x := by linarith
  unfold growth
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  have z : den x ≤ num s x * log x :=
    h.trans (mul_le_mul_of_nonneg_right v p.le)
  have q : x ≤ x * num s x / den x * log x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ e,mul_assoc]
    exact mul_le_mul_of_nonneg_left z hx.le
  linarith only [q,p]

theorem feasible (hx : 0 < x) (hl : 1 ≤ log x) (hs : 3 ≤ s) (ls : 2 + log s ≤ s) :
    Test x (growth s x) (log x) (2*x/(log x)^3) s := by
  have p : 0 < log x := by linarith
  obtain ⟨b,z⟩ := growth_large hx hl hs
  have e := (den_bounds hl).1
  have d : 0 < den x := by linarith
  refine ⟨b,hl,?_,hs,ls,?_⟩
  · apply (log_nonneg_iff (by positivity)).mp
    rw [den_eq hx hl] at e
    linarith only [e]
  have g : 1+2*x/growth s x ≤ 3*log x := by
    have v : 2*x/growth s x ≤ 2*log x := (div_le_iff₀ (by linarith : 0 < growth s x)).mpr
      (by linarith only [z])
    linarith only [v,hl]
  rw [← den_eq hx hl]
  calc
    _ ≤ 2*x/(log x)^3 * log x * (3*log x) + s*(1+2/log x)*x :=
      add_le_add_left (mul_le_mul_of_nonneg_left g (by positivity)) _
    _ = den x * (growth s x - 1) := by
      unfold growth num
      field_simp
      ring

end Uniform

theorem erdos112_all_sizes {n : ℕ} {s : ℝ}
    (hl : 1 ≤ log (n : ℝ)) (hs : 3 ≤ s) (ls : 2 + log s ≤ s) (j : ℕ) :
    (directed n (j+2) : ℝ) ≤ n * Uniform.growth s n ^ j := by
  have hn : 1 ≤ n := by
    by_contra! z
    have : n = 0 := by omega
    norm_num [this] at hl
  exact erdos112_criterion hn (Uniform.feasible (by positivity) hl hs ls) j

#print axioms Uniform.feasible
#print axioms erdos112_all_sizes
end Bounds112
