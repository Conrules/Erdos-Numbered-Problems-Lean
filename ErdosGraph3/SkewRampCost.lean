import ErdosGraph3.SkewRampList

/-!
# A quartic cost bound for the linear profile

Sum the entropy estimates using the second and fourth power sums
of the first m odd integers.
-/

noncomputable section
namespace Bounds563.Ramp
open Finset Filter Real Bounds563 Bounds563.Taylor Bounds563.Profile
open scoped Classical

variable {n m r t k j : ℕ} {α β c d p q u v x y z a b : ℝ}

theorem profile_cost (b : a < 1)
    (v : ∀ j : ℕ, j < m → 0 ≤ (2*(j:ℝ)+1)*z ∧ (2*(j:ℝ)+1)*z ≤ a) :
    proper (ramp z m) ∧
    cost (ramp z m) ≤ z^2/2 * second m + 1/(1-a^2) * z^4/12 * fourth m := by
  induction m with
  | zero =>
    exact ⟨by simp [proper,ramp],by simp [cost,ramp,second,fourth]⟩
  | succ j ih =>
    obtain ⟨l,q⟩ := v j (Nat.lt_succ_self _)
    obtain ⟨f,g⟩ := ih (fun i u => v i (by omega))
    rw [ramp,cost,Nat.cast_succ,second_step,fourth_step]
    refine ⟨proper_cons.mpr ⟨⟨tol_pos (q.trans_lt b),tol_le l⟩,f⟩,?_⟩
    linarith only [envelope l q b,g]

lemma second_upper (a : 0 ≤ x) : second x ≤ 4*x^3/3 := by
  unfold second
  linarith only [a]

lemma fourth_upper (a : 1 ≤ x) : fourth x ≤ 16*x^5/5 := by
  have l : x ≤ x^3 := by
    linarith only [pow_le_pow_right₀ a (by decide : 1 ≤ 3)]
  unfold fourth
  linarith only [l,a]
#print axioms profile_cost
#print axioms second_upper
#print axioms fourth_upper
end Bounds563.Ramp
