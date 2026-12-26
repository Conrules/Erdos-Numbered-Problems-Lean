import ErdosGraph3.BipartiteNonsquare

/-!
# Separating the principal and residual subspaces

Let X be a regular symmetric rational matrix of row sum d
with X^2 + E = sI + tJ. Assume E has zero row sums and
trace zero. The range of E contributes all the trace of X
apart from the principal eigenvalue if s is a nonsquare.
-/

noncomputable section
namespace Bounds558.Trace
open Matrix Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  {E X P Q : Matrix V V ℚ}
variable {s : ℕ} {d t l : ℚ} {D B W : Matrix V V ℚ}

def J (V : Type) : Matrix V V ℚ := Matrix.of fun _ _ => 1
omit [Fintype V] [DecidableEq V] in
@[simp] theorem J_entry (i j : V) : J V i j = 1 := rfl

structure Regular (X E : Matrix V V ℚ) (s : ℕ) (d t : ℚ) : Prop where
  symm : Xᵀ = X
  rows : ∀ i, ∑ j, X i j = d
  symmetric : Eᵀ = E
  vanish : ∀ i, ∑ j, E i j = 0
  zero : E.trace = 0
  square : X*X + E = (s:ℚ) • (1 : Matrix V V ℚ) + t • J V

theorem Regular.xj (h : Regular X E s d t) : X*J V = d • J V := by
  ext i j
  simp [Matrix.mul_apply,h.rows]

theorem Regular.jx (h : Regular X E s d t) : J V*X = d • J V := by
  have a := congrArg Matrix.transpose h.xj
  have e : (J V)ᵀ = J V := rfl
  rwa [transpose_mul,h.symm,e,transpose_smul,e] at a

theorem Regular.ej (h : Regular X E s d t) : E*J V = 0 := by
  ext i j
  simp [Matrix.mul_apply,h.vanish]

theorem Regular.jp (h : Regular X E s d t) (p : Projector E P) : J V*P = 0 := by
  apply p.vanish
  have a := congrArg Matrix.transpose h.ej
  have e : (J V)ᵀ = J V := rfl
  rwa [transpose_mul,h.symmetric,e,transpose_zero] at a

theorem Regular.pj (h : Regular X E s d t) (p : Projector E P) : P*J V = 0 := by
  have a := congrArg Matrix.transpose (h.jp p)
  have e : (J V)ᵀ = J V := rfl
  rwa [transpose_mul,p.symmetric,e,transpose_zero] at a

theorem Regular.xp (h : Regular X E s d t) (p : Projector E P) : X*P = P*X := by
  apply p.comm h.symm
  rw [eq_sub_of_add_eq' h.square,mul_sub,sub_mul,mul_add,add_mul,Matrix.mul_smul,
    Matrix.smul_mul,mul_one,one_mul,Matrix.mul_smul,Matrix.smul_mul,h.jx,h.xj,mul_assoc]

theorem Regular.norm (h : Regular X E s d t) (p : Projector E P) :
    (X*P*(X*P)).trace = (s:ℚ) * P.trace := by
  have e : X*X*P + E = (s:ℚ) • P := by
    rw [← p.right,← add_mul,h.square,add_mul,Matrix.smul_mul,Matrix.smul_mul,h.jp p,
      smul_zero,add_zero,one_mul]
  rw [← mul_assoc,mul_assoc X P X,← h.xp p,← mul_assoc,mul_assoc (X*X),p.proj,
    eq_sub_of_add_eq e,trace_sub,trace_smul,h.zero,sub_zero,smul_eq_mul]

theorem Regular.sum_trace [Nonempty V] (h : Regular X E s d t) (p : Projector E P)
    (pos : 0 < s) (irr : ¬ IsSquare s) : (X*P).trace = X.trace - d := by
  let N := (Fintype.card V : ℚ)
  have n : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α := V))
  let S := N⁻¹ • J V
  have ss : J V * J V = N • J V := by ext i j; simp [Matrix.mul_apply,N]
  have js : J V * S = J V := by
    unfold S
    rw [Matrix.mul_smul,ss,inv_smul_smul₀ n.ne']
  have id : S*S = S := by
    change (N⁻¹ • J V) * S = N⁻¹ • J V
    rw [Matrix.smul_mul,js]
  have a : P*S = 0 := by unfold S; rw [Matrix.mul_smul,h.pj p,smul_zero]
  have b : S*P = 0 := by unfold S; rw [Matrix.smul_mul,h.jp p,smul_zero]
  have c : S*X = X*S := by unfold S; rw [Matrix.smul_mul,Matrix.mul_smul,h.jx,h.xj]
  have f : (X*S).trace = d := by
    have u : (J V).trace = N := by simp [Matrix.trace,N]
    unfold S
    rw [Matrix.mul_smul,h.xj,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,u]
    field_simp
  let Q := (1 : Matrix V V ℚ) - (S+P)
  have q : Q*Q = Q := by
    have r : (S+P)*(S+P) = S+P := by
      rw [add_mul,mul_add,mul_add,id,p.proj,a,b,add_zero,zero_add]
    unfold Q
    rw [mul_sub,mul_one,sub_mul,r,one_mul,sub_self,sub_zero]
  have w : Q*X = X*Q := by
    unfold Q
    rw [sub_mul,mul_sub,one_mul,mul_one,add_mul,mul_add,c,h.xp p]
  have eq : E*Q = 0 := by
    have g : E*S = 0 := by unfold S; rw [Matrix.mul_smul,h.ej,smul_zero]
    unfold Q
    rw [mul_sub,mul_one,mul_add,g,p.right,zero_add,sub_self]
  have jq : J V * Q = 0 := by
    unfold Q
    rw [mul_sub,mul_one,mul_add,js,h.jp p,add_zero,sub_self]
  have a2 : X*X*Q = (s:ℚ) • Q := by
    rw [eq_sub_of_add_eq h.square,sub_mul,add_mul,Matrix.smul_mul,Matrix.smul_mul,
      eq,jq,smul_zero,add_zero,sub_zero,one_mul]
  have z := trace_zero pos irr q w a2
  unfold Q at z
  rw [mul_sub,mul_one,mul_add,trace_sub,trace_add,f] at z
  linarith

#print axioms Regular.norm
#print axioms Regular.sum_trace
end Bounds558.Trace
