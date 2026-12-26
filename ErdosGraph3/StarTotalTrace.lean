import ErdosGraph3.StarProjection

/-!
# From the modular obstruction to a zero trace on the cycle sums
-/

noncomputable section
namespace Bounds552.Two
open Matrix
variable {V : Type} [Fintype V] [DecidableEq V] (s : Steps (ZMat V))
  {l b m : ℕ} {A J : ZMat V}

theorem sum_square (e : (A+J)*(A+J) = m • (1 : ZMat V) + b • J - s.w 2)
    (h : ∃ i, m = 4*i+3) (f : 4 ∣ b) :
    ∃ D : ZMat V, (A+J)*(A+J) = 1+1+1+(D+D)+(D+D)-s.w 2 := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := f
  refine ⟨u • (1 : ZMat V) + v • J,?_⟩
  rw [e,add_nsmul,mul_smul,mul_smul]
  simp only [show (4:ℕ) = 2+2 by decide,show (3:ℕ) = 1+2 by decide,
    add_nsmul,two_nsmul,one_nsmul]
  abel

theorem total_trace (per : s.p^(2*l+1) = 1)
    (step : Commute A (s.w 1)) (jp : J*s.p = J) (jc : Commute J (s.w 1))
    (e : (A+J)*(A+J) = m • (1 : ZMat V) + b • J - s.w 2)
    (h : ∃ i, m = 4*i+3) (f : 4 ∣ b)
    (ta : A.trace = 0) (tw : (A*s.w 1).trace = 0) :
    (A*s.total l).trace = 0 := by
  obtain ⟨D,hD⟩ := sum_square s e h f
  have a : (A+J)*(A+J)*s.test l = m • s.test l - s.w 2*s.test l := by
    rw [e,sub_mul,add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,
      s.test_zero jp,smul_zero,add_zero]
  have q := odd_trace s per (step.add_left jc) hD (fun _ h => s.test_comm h l)
    (s.test_kill per) a
  rw [add_mul,s.test_zero jp,add_zero,Steps.test,mul_sub,Matrix.mul_smul,mul_add A,
    Matrix.mul_one,trace_sub,trace_smul,trace_add,ta,tw,add_zero,smul_zero,
    zero_sub,neg_eq_zero] at q
  exact q

#print axioms total_trace
end Bounds552.Two
