import ErdosGraph3.OddRow
import ErdosGraph3.OddDecay

/-!
# A simultaneous choice of inverse weights

Independence across colours turns the row-moment bound into a product.
The number of rows enters only once through the union bound.
-/

namespace Bounds609.Sample
noncomputable section
open Real Finset
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k L : ℕ}

theorem select_denominators (hk : 14 ≤ k) (hN : Fintype.card V = 2^k+1)
    (hl : L = 7 * Fintype.card V)
    (μ : Fin k → V → V → ℝ) (hμ : ∀ i x z, 0 ≤ μ i x z) (hp : ∀ i x, 0 < μ i x x) :
    ∃ ξ : Fin k → V → Fin L, ∀ x,
      (∑ i, score (μ i x) (ξ i)) ≤ 681/200*k := by
  have hL : 0 < L := by rw [hl,hN]; positivity
  let _ : NeZero L := ⟨hL.ne'⟩
  let cost := fun (ξ : Fin k → V → Fin L) (x : V) =>
    exp (∑ i, score (μ i x) (ξ i))
  have upper (x : V) : avg (fun ξ => cost ξ x) ≤ (8 * exp (5/8))^k := by
    have eq (ξ : Fin k → V → Fin L) :
        cost ξ x = ∏ i, exp (score (μ i x) (ξ i)) := Real.exp_sum _ _
    simp_rw [eq]
    rw [avg_prod (fun i (t : V → Fin L) => exp (score (μ i x) t))]
    calc
      _ ≤ ∏ _i : Fin k, 8 * exp (5/8) := by
        refine prod_le_prod (fun i _ => avg_zero_le fun _ => (exp_pos _).le) ?_
        exact fun i _ => row_moment hL hl.ge (hμ i x) ⟨x,hp i x⟩
      _ = _ := by simp
  by_contra! hf
  have low (ξ : Fin k → V → Fin L) : exp (681/200*k) ≤ ∑ x, cost ξ x := by
    obtain ⟨x,hx⟩ := hf ξ
    exact (exp_le_exp.mpr hx.le).trans (single_le_sum (f := cost ξ)
      (fun _ _ => (exp_pos _).le) (mem_univ x))
  have h := avg_mono low
  rw [avg_const,avg_sum] at h
  have hh := h.trans (sum_le_sum fun x _ => upper x)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  exact (budget_fit hk hN).not_ge hh

#print axioms select_denominators
end
end Bounds609.Sample
