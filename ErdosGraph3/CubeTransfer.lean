import ErdosGraph3.CubeStateLimit

/-!
# Trading edge edits for exceptional words

Both sides of a swap are checked. At a discrepancy between two
graphs we may therefore mark just the changed input as exceptional.
The cost is exactly the normalized edge edit distance.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph
variable {M : Type} [AddCommMonoid M] {D : Gauge M} {n k : ℕ} {H K : Graph n}
  {ρ γ δ Γ : ℝ}

theorem edit_sum (hn : 0 < n) (h : H ≤ cube n) (g : K ≤ cube n)
    (c : (edits H K : ℝ) ≤ δ * n * 2^(n-1)) :
    (∑ i, err (edgeRule H) (edgeRule K) i) ≤ δ * n := by
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2^n by positivity)).mp
  rw [edit_identity h g]
  have e : (2 : ℝ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [e]
  linarith only [c]

theorem Gauge.Regular.transfer (a : D.Regular k ρ γ K)
    (hn : 0 < n) (h : H ≤ cube n) (g : K ≤ cube n)
    (c : (edits H K : ℝ) ≤ δ * n * 2^(n-1)) (u : γ + δ ≤ Γ) :
    D.Regular k ρ Γ H := by
  obtain ⟨z,bad,t,s,p⟩ := a
  let b (i : Fin n) (x : Finset (Fin n)) := bad i x ∨ edgeRule H i x ≠ edgeRule K i x
  refine ⟨z,b,t,?_,?_⟩
  · intro i hi v hv w hw e x nv nw byv byw gap
    have r := not_or.mp byv
    have m := not_or.mp byw
    rw [not_not.mp r.2,not_not.mp m.2]
    exact s i hi v hv w hw e x nv nw r.1 m.1 gap
  · have y (i : Fin n) (_ : i ∈ univ) :
        risk b i ≤ risk bad i + err (edgeRule H) (edgeRule K) i := by
      unfold risk err
      rw [← (uniform _).add]
      apply (uniform _).mono
      intro x
      by_cases a : bad i x
      · simp only [b,a,true_or]
        exact le_add_of_nonneg_right (ind_nn _)
      · simp only [b,a,false_or]
        exact le_add_of_nonneg_left (ind_nn _)
    have v := sum_le_sum y
    rw [sum_add_distrib] at v
    exact v.trans ((add_le_add p (edit_sum hn h g c)).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)))

#print axioms edit_sum
#print axioms Gauge.Regular.transfer
end Bounds86
