import ErdosGraph3.BipartitePrincipal

/-!
# Two rank estimates using sums of squares

Write W = XP, with P the projection onto the residual image.
Suppose B is the adjacency matrix inside a block of l vertices,
regular of degree r=l-s, and BP=W. If tr(W)=-l, the trace
on the remaining part of B equals l, strictly larger than the
principal eigenvalue r. Thus that remaining part has squared
norm strictly larger than r^2. It follows that rank P < r.

On the other hand tr(W)^2 <= rank(P) tr(W^2) = s rank(P)^2.
The combination is particularly useful near t = k.
-/

noncomputable section
namespace Bounds558.Trace
open Matrix Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  {E X P Q : Matrix V V ℚ}
variable {s : ℕ} {d t l : ℚ} {D B W : Matrix V V ℚ}
variable {r : ℚ} {M : Matrix V V ℚ}

theorem natural_rank (p : Projector E P) : ∃ g : ℕ, P.trace = g := by
  have u : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P ∘ₗ Matrix.toLin' P = Matrix.toLin' P
    rw [← toLin'_mul,p.proj]
  exact ⟨_,P.trace_toLin'_eq.symm.trans
    ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr u).trace⟩

omit [DecidableEq V] in
theorem sum_sq (u : Qᵀ = Q) : (Q*Q).trace = ∑ i, ∑ j, Q i j ^ 2 := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,sq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have v : Q j i = Q i j := congrArg (fun A : Matrix V V ℚ => A i j) u
  rw [v]

omit [DecidableEq V] in
theorem square_pos (u : Qᵀ = Q) (n : Q.trace ≠ 0) : 0 < (Q*Q).trace := by
  have e : ∃ i, Q i i ≠ 0 := by
    by_contra! h
    exact n (by simp [Matrix.trace,h])
  obtain ⟨i,hi⟩ := e
  rw [sum_sq u]
  have q := single_le_sum (f := fun j => Q i j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  exact (sq_pos_of_ne_zero hi).trans_le (q.trans (single_le_sum
    (f := fun z => ∑ j, Q z j ^ 2) (fun z _ => sum_nonneg fun j _ => sq_nonneg _) (mem_univ i)))

omit [DecidableEq V] in
theorem strict_remainder (u : Bᵀ = B) (v : Mᵀ = M) (p : 0 < l)
    (a : M*M = l • M) (h : B*M = r • M)
    (b : B.trace = l) (c : M.trace = l) (n : r < l) : r^2 < (B*B).trace := by
  let R := l • B - r • M
  have e : Rᵀ = R := by unfold R; rw [transpose_sub,transpose_smul,transpose_smul,u,v]
  have t : R.trace ≠ 0 := by
    unfold R
    rw [trace_sub,trace_smul,trace_smul,b,c,smul_eq_mul,smul_eq_mul,← sub_mul]
    exact mul_ne_zero (sub_pos.mpr n).ne' p.ne'
  have z := square_pos e t
  have h' : M*B = r • M := by
    have f := congrArg Matrix.transpose h
    rwa [transpose_mul,u,v,transpose_smul,v] at f
  unfold R at z
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,h,h',a,trace_sub,trace_smul,
    smul_eq_mul,c] at z
  apply lt_of_mul_lt_mul_left _ (sq_nonneg l)
  linarith only [z]

theorem rank_lower (u : Wᵀ = W) (p : Projector E P)
    (a : P*W = W) (b : W*P = W)
    (h : W.trace = -l) (n : 0 < l)
    (g : (W*W).trace = (s:ℚ)*P.trace) :
    l^2 ≤ (s:ℚ) * P.trace^2 := by
  have e := square_pos u (show W.trace ≠ 0 from h.trans_ne (neg_ne_zero.mpr n.ne'))
  obtain ⟨k,hk⟩ := natural_rank p
  have pk : 0 < P.trace := by
    have f : 0 ≤ P.trace := hk.symm ▸ Nat.cast_nonneg k
    rcases f.eq_or_lt with c|c
    · rw [g,← c,mul_zero] at e
      exact False.elim (lt_irrefl _ e)
    · exact c
  let R := P.trace • W + l • P
  have v : Rᵀ = R := by unfold R; rw [transpose_add,transpose_smul,transpose_smul,u,p.symmetric]
  have d : 0 ≤ (R*R).trace := by rw [sum_sq v]; exact sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  unfold R at d
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,a,b,p.proj,trace_add,
    trace_smul,smul_eq_mul,g,h] at d
  apply le_of_mul_le_mul_left _ pk
  linarith only [d]

#print axioms strict_remainder
#print axioms rank_lower
end Bounds558.Trace
