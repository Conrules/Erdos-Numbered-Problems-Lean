import ErdosGraph3.OddPotential
import Mathlib.Algebra.BigOperators.Field

/-!
# Averaging over finitely many denominators

We sum over the proposed maximum by integrating a rational upper
bound for a decreasing exponential. All distributions here are finite.
-/

namespace Bounds609.Sample
noncomputable section
open Real Finset

variable {U V : Type*} [Fintype U] [Fintype V]

def avg (g : V → ℝ) : ℝ := (∑ x, g x) / Fintype.card V

theorem avg_mono {g h : V → ℝ} (a : ∀ x, g x ≤ h x) : avg g ≤ avg h :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => a x) (by positivity)

theorem avg_zero_le {g : V → ℝ} (a : ∀ x, 0 ≤ g x) : 0 ≤ avg g :=
  div_nonneg (sum_nonneg fun x _ => a x) (by positivity)

theorem avg_const [Nonempty V] (c : ℝ) : avg (fun _ : V => c) = c := by
  have hp : 0 < Fintype.card V := Fintype.card_pos
  rw [avg,sum_const,card_univ,nsmul_eq_mul]
  field_simp

omit [Fintype U] in
theorem avg_sum (s : Finset U) (g : V → U → ℝ) :
    avg (fun x => ∑ u ∈ s, g x u) = ∑ u ∈ s, avg (fun x => g x u) := by
  simp only [avg]
  rw [sum_comm, sum_div]

theorem avg_prod [DecidableEq U] (g : U → V → ℝ) :
    avg (fun x : U → V => ∏ u, g u (x u)) = ∏ u, avg (g u) := by
  simp only [avg, Fintype.card_fun, Nat.cast_pow, prod_div_distrib, prod_const, card_univ]
  rw [Fintype.prod_sum]

private theorem step_exp {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) :
    exp (-(u * (x+1))) ≤
      (x+1)/(1 + u*(x+1)/2) - x/(1 + u*x/2) := by
  have hh : (1 + u*(x+1)/2) * (1 + u*x/2) ≤ exp (u*(x+1)) := by
    have he : exp (u*(x+1)) = exp (u*(x+1)/2) * exp (u*(x+1)/2) := by
      rw [← exp_add,add_halves]
    rw [he]
    have h1 := Real.add_one_le_exp (u*(x+1)/2)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (exp_pos _).le
  rw [exp_neg,inv_eq_one_div]
  refine (one_div_le_one_div_of_le (by positivity) hh).trans_eq ?_
  field_simp
  ring

/-- The Riemann sum has a rational majorant with a good small-u limit. -/
theorem avg_exp {L : ℕ} (hL : 0 < L) {u : ℝ} (hu : 0 ≤ u) :
    avg (fun s : Fin L => exp (-(u * (s.val+1)))) ≤ 1 / (1 + u * L / 2) := by
  let f (i : ℕ) := (i:ℝ)/(1 + u*i/2)
  have a : (∑ s : Fin L, exp (-(u * (s.val+1)))) ≤ f L := by
    rw [Fin.sum_univ_eq_sum_range (fun i => exp (-(u * (i+1)))) L]
    calc
      _ ≤ ∑ i ∈ range L, (f (i+1) - f i) := by
        refine sum_le_sum fun i _ => ?_
        unfold f
        push_cast
        exact step_exp hu (by positivity)
      _ = _ := by rw [sum_range_sub f L]; simp [f]
  rw [avg,Fintype.card_fin]
  refine (div_le_div_of_nonneg_right a (by positivity : 0 ≤ (L:ℝ))).trans_eq ?_
  unfold f
  field_simp

end
end Bounds609.Sample
