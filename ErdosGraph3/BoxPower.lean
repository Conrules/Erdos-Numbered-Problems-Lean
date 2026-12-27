import ErdosGraph3.BoxZhu

/-!
# Elementary growth estimates for the ordinary splitting cost

The baseline cost absorbs every fixed polynomial. Stopping a
binary expansion at W gives a further multiplicative factor H
if all its leaf parameters are at least H below the target n.
-/

namespace Bounds609.Box
variable {n m W H : ℕ}

theorem Z_power (p u : ℕ) (hm : 0 < m) (h : 4^p * (m+u) ≤ n) :
    u^p ≤ Z n m := by
  induction p generalizing m with
  | zero =>
    rw [pow_zero]
    exact Z_pos _ _
  | succ p ih =>
    rw [pow_succ] at h
    have he : m+u ≤ n :=
      le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h
    have hf : 4^p * (2*(m+u)+u) ≤ n := by
      refine le_trans ?_ h
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [pow_succ',mul_comm]
    have ht := Nat.mul_le_mul_left u (ih (by omega) hf)
    have hl := Z_lower hm u he
    rw [mul_comm]
    omega

theorem Z_large (C p : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, C*n^p ≤ Z n 1 := by
  let D := 4^(p+1)
  have hp : 0 < D := by unfold D; positivity
  refine ⟨(C*(4*D)^p+1)*(2*D),?_⟩
  intro n hn
  let u := n / (2*D)
  have hu : C*(4*D)^p+1 ≤ u := (Nat.le_div_iff_mul_le (by positivity)).mpr hn
  have hh : u*(2*D) ≤ n := Nat.div_mul_le_self _ _
  have he : D*(1+u) ≤ n := by
    refine le_trans ?_ hh
    nlinarith [Nat.mul_le_mul_left D (show 1 ≤ u by omega)]
  have hlt : n < (u+1)*(2*D) := by
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self u)
  have hq : n ≤ 4*D*u := by
    nlinarith [Nat.mul_le_mul_left D (show 1 ≤ u by omega)]
  calc
    _ ≤ C*(4*D*u)^p := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hq _)
    _ = C*(4*D)^p*u^p := by rw [mul_pow,mul_assoc]
    _ ≤ u*u^p := Nat.mul_le_mul_right _ (by omega)
    _ = u^(p+1) := (pow_succ' _ _).symm
    _ ≤ _ := Z_power _ _ (by decide) he

theorem Z_scale (h : 2*W + H ≤ n) (hm : 0 < m) (hw : m ≤ 2*W) :
    H * Z W m ≤ Z n m := by
  induction he : W-m using Nat.strong_induction_on generalizing m with
  | h k ih =>
    rcases lt_or_ge m W with hu|hu
    · rw [Z_eq hm hu,Z_eq hm (show m < n by omega),mul_add]
      exact Nat.add_le_add (ih _ (by omega) (by omega) (by omega) rfl)
        (ih _ (by omega) (by omega) (by omega) rfl)
    · rw [Z_stop hu,mul_one]
      have := Z_linear (n := n) hm
      omega

#print axioms Z_large
#print axioms Z_scale
end Bounds609.Box
