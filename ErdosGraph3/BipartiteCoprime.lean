import ErdosGraph3.BipartiteLine

/-!
# The residual cannot vanish for any t

The trace argument gives a divisibility condition even outside
the range t²+t < d. Here d−t=tm+1 is coprime to t. This works
whether or not d−t is a square.
-/

noncomputable section
namespace Bounds558.Extremal
open Bounds552 Matrix Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {A : Matrix V V ℝ} {d t : ℕ}

theorem trace_divisor (pos : 0 < t) (big : t < d)
    (z : A.trace = 0) (sym : ∀ x y, A x y = A y x)
    (reg : ∀ x, ∑ y, A x y = d)
    (sq : A*A = ((d:ℝ)-t) • (1 : Matrix V V ℝ) + (t:ℝ) • J V) : (d:ℤ)-t ∣ (t:ℤ)^2 := by
  let N := (Fintype.card V:ℝ)
  have n : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α := V))
  let S := N⁻¹ • J V
  have left : J V * A = (d:ℝ) • J V := by
    ext x y
    simp only [Matrix.mul_apply,J_apply,one_mul,Matrix.smul_apply,smul_eq_mul,mul_one]
    rw [← reg y]
    exact Finset.sum_congr rfl fun a _ => sym a y
  have right : A * J V = (d:ℝ) • J V := by
    ext x y
    simp [Matrix.mul_apply,reg]
  have js : J V*S = J V := by
    unfold S
    rw [Matrix.mul_smul,ones_sq,← show N = (Fintype.card V:ℝ) from rfl,inv_smul_smul₀ n.ne']
  have ss : S*S = S := by rw [show S = N⁻¹ • J V from rfl,Matrix.smul_mul]; exact congrArg _ js
  have sc : Commute S A := (show Commute (J V) A from left.trans right.symm).smul_left _
  have tr : (A*S).trace = (d:ℝ) := by
    unfold S
    rw [Matrix.mul_smul,right,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,trace_J,
      ← show N = (Fintype.card V:ℝ) from rfl]
    field_simp
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have e : (1-S)*(1-S) = 1-S := by
    rw [mul_sub,mul_one,sub_mul,ss,one_mul,sub_self,sub_zero]
  have p : A*A*(1-S) = ((m:ℝ)-r) • (1-S) := by
    rw [sq,add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,mul_sub (J V),mul_one,js,sub_self,
      smul_zero,add_zero,Nat.cast_succ,Nat.cast_succ,add_sub_add_right_eq_sub]
  have a := Two.rank_divisibility (by omega : r < m) e ((Commute.one_left _).sub_left sc)
    p (by rw [mul_sub,mul_one,trace_sub,z,tr,Nat.cast_succ,zero_sub])
  simpa only [Nat.cast_succ,add_sub_add_right_eq_sub] using a

omit [DecidableEq V] [Nonempty V] in
theorem Frame.nonzero {G : SimpleGraph V} [DecidableRel G.Adj]
    {m b : ℕ} {H : Finset V} (w : Frame G m t b H) : rem G m t ≠ 0 := by
  intro z
  have r := w.no_extra z
  subst b
  have a := trace_divisor (d := top m t) w.pos (by unfold top; omega)
    (plus_trace G m t) (plus_symm G m t) w.plus_reg (w.plus_sq z)
  have v : ((top m t:ℤ)-t) ∣ 1 := by
    have e : (1:ℤ) = ((top m t:ℤ)-t)*(1-t*m) + (t:ℤ)^2*(m:ℤ)^2 := by
      unfold top
      push_cast
      ring
    rw [e]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left a _)
  have c := Int.le_of_dvd (by decide : (0:ℤ) < 1) v
  have f : 0 < (t:ℤ)*m := by exact_mod_cast Nat.mul_pos w.pos (lt_of_lt_of_le (by decide) w.large)
  unfold top at c
  push_cast at c
  linarith only [f,c]

#print axioms Frame.nonzero
end Bounds558.Extremal
