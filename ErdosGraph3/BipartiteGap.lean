import ErdosGraph3.BipartiteLattice

/-!
# A quantitative form of the cubic obstruction

Instead of discarding the squared norm of 2XU−rU, retain
the integral lower bound on the high-by-low rectangle.
-/

noncomputable section
namespace Bounds558.Trace
open Matrix Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
  {E X P : Matrix V V ℚ}
  {s : ℕ} {d t r c : ℚ} {L : Finset V}

local notation "B" => cut L X
local notation "M" => cut L (J V)
local notation "W" => X*P
local notation "l" => (#L:ℚ)

omit [DecidableEq V] in
theorem error_eq {A D : Matrix V V ℚ} {u : ℚ}
    (ha : Aᵀ = A) (hd : Dᵀ = D) (hv : A*A*D = u • D) (q : ℚ) :
    (((2:ℚ) • (A*D) - q • D)ᵀ * ((2:ℚ) • (A*D) - q • D)).trace =
     (q^2+4*u)*(D*D).trace - 4*q*(A*(D*D)).trace := by
  have f : (A*D)ᵀ * (A*D) = u • (D*D) := by
    rw [transpose_mul,ha,hd,mul_assoc,← mul_assoc A A,hv,Matrix.mul_smul]
  have e : (A*D)ᵀ*D = D*(A*D) := by rw [transpose_mul,ha,hd,mul_assoc]
  have m : (D*(A*D)).trace = (A*(D*D)).trace := by rw [trace_mul_comm,mul_assoc]
  simp only [transpose_sub,transpose_smul,hd,sub_mul,mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,f,e,trace_sub,trace_smul,smul_eq_mul,m]
  ring

def gap (s t r m : ℚ) :=
  4*r*((2*s-r)*(s+r)-r^3) + 4*m*(t*r-3*(s+r))*(4*(s+r)-t*r) -
  (r^2+4*s)*s*r

def Band (s t r m : ℚ) : Prop :=
  0 ≤ r ∧ 3*(s+r) ≤ t*r ∧ t*r ≤ 4*(s+r) ∧ 0 < gap s t r m

namespace Stage
variable (a : Stage X E P s d t r L)
include a

theorem impossible_band {m : ℚ} {T : Finset V}
    (pos : ∀ i j, 0 ≤ X i j) (short : ∀ i j, 0 ≤ E i j + M i j)
    (ints : integral X) (out : ∀ i ∈ T, i ∉ L)
    (rows : ∀ i ∈ T, ∑ j ∈ L, X i j = t)
    (big : m*l ≤ (#T:ℚ)) (band : Band s t r m) : False := by
  obtain ⟨hr,hu,hv,hb⟩ := band
  let c := r/l
  have hl : 0 < l := by exact_mod_cast a.present
  have h : c*l = r := div_mul_cancel₀ r hl.ne'
  have hc := a.lattice h r ints out rows
  have he := error_eq a.reg.symm (a.symMiddle _) (a.middle_action h) r
  unfold lossMatrix at hc
  rw [he,a.middle_norm h] at hc
  have h1 : 0 ≤ t*c-3 := by
    apply nonneg_of_mul_nonneg_left _ hl
    rw [sub_mul,mul_assoc,h,a.gap]
    linarith only [hu]
  have h2 : 0 ≤ 4-t*c := by
    apply nonneg_of_mul_nonneg_left _ hl
    rw [sub_mul,mul_assoc t c,h,a.gap]
    linarith only [hv]
  have ht : 0 ≤ l * (4*(t*c-3)*(4-t*c)) := by positivity
  have hw := (mul_le_mul_of_nonneg_right big ht).trans hc
  have h3 : m*l*(l*(4*(t*c-3)*(4-t*c))) = 4*m*(t*r-3*l)*(4*l-t*r) := by
    conv_rhs =>
      rw [← h]
    ring
  rw [h3] at hw
  have z := a.middle_cube h pos short
  have hz := mul_le_mul_of_nonneg_left z hr
  have hu' := mul_le_mul_of_nonneg_left (a.rank_weight r) (Nat.cast_nonneg (α := ℚ) s)
  unfold Trace.gap at hb
  rw [a.gap] at hw hz hu'
  linarith only [hw,hz,hu',hb]

end Stage
#print axioms Stage.impossible_band
end Bounds558.Trace
