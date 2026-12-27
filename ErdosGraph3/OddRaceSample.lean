import ErdosGraph3.OddRaceRow
import ErdosGraph3.OddSharpSample

/-!
# Sampling with the joint exponential estimate
-/

namespace Bounds609.Race
noncomputable section
open Real Finset Sharp
open Sample (avg avg_mono avg_const avg_sum avg_prod avg_zero_le)

def rate (a : ℕ) : ℝ := (4/3 * (1.9338+loss a) + 3/4) * 800/799
variable {k N L a : ℕ}

theorem log_factor : log (35/13) < 0.9905 := by
  rw [log_lt_iff_lt_exp (by norm_num),show (0.9905:ℝ) = 1+(-0.0095) by norm_num,exp_add]
  have h : 0.9905 ≤ exp (-0.0095) := by linarith [add_one_le_exp (-0.0095)]
  exact lt_of_lt_of_le (by norm_num : (35:ℝ)/13 < 2.71828 * 0.9905)
    (mul_le_mul (by linarith [exp_one_gt_d9]) h (by norm_num) (exp_pos _).le)

theorem budget_fit (hk : 12 ≤ k) (hN : N = 2^k+1) (a : ℕ) :
    (N:ℝ) * (35/13 * exp (1/4+loss a))^k < exp ((1.9338+loss a)*k) := by
  have hn : (0:ℝ) < N := by rw [hN]; positivity
  have hu : (12:ℝ) ≤ k := by exact_mod_cast hk
  rw [← log_lt_iff_lt_exp (by positivity),log_mul (by positivity) (by positivity),log_pow,
    log_mul (by norm_num) (by positivity),log_exp]
  nlinarith [Sharp.log_order hk hN,log_factor]

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem choose (hk : 12 ≤ k) (hN : Fintype.card V = 2^k+1)
    (hl : L = 2^a * Fintype.card V)
    (μ : Fin k → V → V → ℝ) (hμ : ∀ i x z, 0 ≤ μ i x z) (hp : ∀ i x, 0 < μ i x x) :
    ∃ ξ : Fin k → V → Fin L, ∀ x,
      (∑ i, score (μ i x) (ξ i)) ≤ (1.9338+loss a)*k := by
  have hL : 0 < L := by rw [hl,hN]; positivity
  have herr : 7/4 * (Fintype.card V:ℝ) ≤ loss a * L := by
    rw [hl,loss]
    push_cast
    field_simp
    linarith
  let _ : NeZero L := ⟨hL.ne'⟩
  let cost := fun (ξ : Fin k → V → Fin L) (x : V) =>
    exp (∑ i, score (μ i x) (ξ i))
  have upper (x : V) : avg (fun ξ => cost ξ x) ≤ (35/13 * exp (1/4+loss a))^k := by
    have eq (ξ : Fin k → V → Fin L) :
        cost ξ x = ∏ i, exp (score (μ i x) (ξ i)) := Real.exp_sum _ _
    simp_rw [eq]
    rw [avg_prod (fun i (t : V → Fin L) => exp (score (μ i x) t))]
    calc
      _ ≤ ∏ _i : Fin k, 35/13 * exp (1/4+loss a) := by
        refine prod_le_prod (fun i _ => avg_zero_le fun _ => (exp_pos _).le) ?_
        exact fun i _ => row hL herr (hμ i x) ⟨x,hp i x⟩
      _ = _ := by simp
  by_contra! hf
  have low (ξ : Fin k → V → Fin L) : exp ((1.9338+loss a)*k) ≤ ∑ x, cost ξ x := by
    obtain ⟨x,hx⟩ := hf ξ
    exact (exp_le_exp.mpr hx.le).trans (single_le_sum (f := cost ξ)
      (fun _ _ => (exp_pos _).le) (mem_univ x))
  have h := avg_mono low
  rw [avg_const,avg_sum] at h
  have hh := h.trans (sum_le_sum fun x _ => upper x)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  exact (budget_fit hk hN a).not_ge hh

#print axioms choose
end
end Bounds609.Race
