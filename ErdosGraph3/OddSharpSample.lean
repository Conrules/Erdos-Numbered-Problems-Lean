import ErdosGraph3.OddSharpRow
import ErdosGraph3.OddDecay

/-!
# Simultaneous sampling with an adjustable range

Take L = 2^a N. Larger values of a reduce the leading coefficient.
Smaller values give a better bound in the first few dimensions.
-/

namespace Bounds609.Sharp
noncomputable section
open Real Finset Sample

def loss (a : ℕ) : ℝ := 7/(4*2^a)
def cost (a : ℕ) : ℝ := (4/3 * (2.043+loss a) + 3/4) * 800/799

variable {k N L a : ℕ}

theorem log_order (hk : 12 ≤ k) (hN : N = 2^k+1) : log N ≤ 0.6932*k := by
  have hu : (12:ℝ) ≤ k := by exact_mod_cast hk
  have h : (4096:ℝ) ≤ 2 ^ k :=
    le_trans (by norm_num : (4096:ℝ) ≤ 2^12)
      (pow_le_pow_right₀ (by norm_num) hk)
  have ha : (N:ℝ) = 2^k * (1 + 1 / (2:ℝ)^k) := by
    rw [hN]
    push_cast
    field_simp
  have hb := log_le_sub_one_of_pos (by positivity : 0 < 1 + 1/(2:ℝ)^k)
  have hc : 1/(2:ℝ)^k ≤ 1/4096 := one_div_le_one_div_of_le (by norm_num) h
  rw [ha,log_mul (by positivity) (by positivity),log_pow]
  nlinarith [log_two_lt_d9]

theorem log_three : log 3 < 1.099 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num),
    show (1.099:ℝ) = 1+0.099 by norm_num,exp_add]
  have h2 : 1.1039 ≤ exp 0.099 := by
    linarith [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.099)]
  exact lt_of_lt_of_le (by norm_num : (3:ℝ) < 2.71828 * 1.1039)
    (mul_le_mul (by linarith [exp_one_gt_d9]) h2 (by norm_num) (exp_pos _).le)

theorem budget_fit (hk : 12 ≤ k) (hN : N = 2^k+1) (a : ℕ) :
    (N:ℝ) * (3 * exp (1/4+loss a))^k < exp ((2.043+loss a)*k) := by
  have hn : (0:ℝ) < N := by rw [hN]; positivity
  have hu : (12:ℝ) ≤ k := by exact_mod_cast hk
  rw [← log_lt_iff_lt_exp (by positivity),log_mul (by positivity) (by positivity),log_pow,
    log_mul (by norm_num) (by positivity),log_exp]
  nlinarith [log_order hk hN,log_three]

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem select_denominators (hk : 12 ≤ k) (hN : Fintype.card V = 2^k+1)
    (hl : L = 2^a * Fintype.card V)
    (μ : Fin k → V → V → ℝ) (hμ : ∀ i x z, 0 ≤ μ i x z) (hp : ∀ i x, 0 < μ i x x) :
    ∃ ξ : Fin k → V → Fin L, ∀ x,
      (∑ i, score (μ i x) (ξ i)) ≤ (2.043+loss a)*k := by
  have hL : 0 < L := by rw [hl,hN]; positivity
  have herr : 7/4 * (Fintype.card V:ℝ) ≤ loss a * L := by
    rw [hl,loss]
    push_cast
    field_simp
    linarith
  let _ : NeZero L := ⟨hL.ne'⟩
  let cost := fun (ξ : Fin k → V → Fin L) (x : V) =>
    exp (∑ i, score (μ i x) (ξ i))
  have upper (x : V) : avg (fun ξ => cost ξ x) ≤ (3 * exp (1/4+loss a))^k := by
    have eq (ξ : Fin k → V → Fin L) :
        cost ξ x = ∏ i, exp (score (μ i x) (ξ i)) := Real.exp_sum _ _
    simp_rw [eq]
    rw [avg_prod (fun i (t : V → Fin L) => exp (score (μ i x) t))]
    calc
      _ ≤ ∏ _i : Fin k, 3 * exp (1/4+loss a) := by
        refine prod_le_prod (fun i _ => avg_zero_le fun _ => (exp_pos _).le) ?_
        exact fun i _ => row_moment hL herr (hμ i x) ⟨x,hp i x⟩
      _ = _ := by simp
  by_contra! hf
  have low (ξ : Fin k → V → Fin L) : exp ((2.043+loss a)*k) ≤ ∑ x, cost ξ x := by
    obtain ⟨x,hx⟩ := hf ξ
    exact (exp_le_exp.mpr hx.le).trans (single_le_sum (f := cost ξ)
      (fun _ _ => (exp_pos _).le) (mem_univ x))
  have h := avg_mono low
  rw [avg_const,avg_sum] at h
  have hh := h.trans (sum_le_sum fun x _ => upper x)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  exact (budget_fit hk hN a).not_ge hh

#print axioms select_denominators
end
end Bounds609.Sharp
