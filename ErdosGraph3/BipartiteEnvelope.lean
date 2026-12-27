import ErdosGraph3.BipartiteSlope

/-!
# Combining the two cubic estimates

If p is the rank of the residual, and a,v are admissible, then
the slope bound on XP and the integral lower bound on the
high-by-low rectangle yield a single inequality affine in p.
Using the exact integrality of p substantially improves this test.
-/

namespace Bounds558.Trace

def coeff (s a v q : ℚ) := (q^2+s)*s-2*q*((s+a^2)*v-2*a*s)

def deficit (s t r m p a v q : ℚ) :=
  2*q*((2*a*v-a^2)*(s+r)-r^3) + m*(t*r-3*(s+r))*(4*(s+r)-t*r)
    - (q^2+s)*s*r + coeff s a v q * p

def feasible (s t r m p : ℚ) : Prop :=
  (s+r)^2 ≤ s*p^2 ∧
  ∀ a v q : ℚ, 0 ≤ q → admissible_slope s (s+r) p a v → deficit s t r m p a v q ≤ 0

theorem feasible.contradict {s t r m p g a v q : ℚ}
    (f : feasible s t r m p) (pg : g ≤ p) (hq : 0 ≤ q)
    (ok : admissible_slope s (s+r) p a v)
    (inc : 0 ≤ coeff s a v q) (pos : 0 < deficit s t r m g a v q) : False := by
  have w := f.2 a v q hq ok
  unfold deficit at pos w
  linarith only [pos,w,mul_le_mul_of_nonneg_left pg inc]

end Bounds558.Trace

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

local notation "U" => middle L X P c

namespace Stage
variable (g : Stage X E P s d t r L)
include g

theorem both_cubes (h : c*l = r) (pos : ∀ i j, 0 ≤ X i j) :
    0 ≤ (X*(U*U)).trace + (X*(W*W)).trace + r^3 := by
  have nb : ∀ i j, 0 ≤ B i j := by
    intro i j
    simp only [cut,Matrix.of_apply]
    split
    · apply pos
    · exact le_rfl
  have nbb : ∀ i j, 0 ≤ (B*B) i j := by
    intro i j
    rw [Matrix.mul_apply]
    exact sum_nonneg fun _ _ => mul_nonneg (nb _ _) (nb _ _)
  have u : 0 ≤ (X*(B*B)).trace := nn_trace_mul pos nbb
  rw [g.middle_square h,mul_sub,mul_sub,trace_sub,trace_sub,Matrix.mul_smul,
    trace_smul,smul_eq_mul,trace_cut_right,g.rim.bm,trace_smul,smul_eq_mul,g.rim.mt]
  linarith only [u,congrArg (fun t => r^2*t) h]

theorem test_rank {m : ℚ} {T : Finset V}
    (pos : ∀ i j, 0 ≤ X i j) (short : ∀ i j, 0 ≤ E i j + M i j)
    (ints : integral X) (out : ∀ i ∈ T, i ∉ L)
    (rows : ∀ i ∈ T, ∑ j ∈ L, X i j = t)
    (mw : 0 ≤ m) (big : m*l ≤ (#T:ℚ)) :
    ∃ n : ℕ, feasible s t r m n := by
  obtain ⟨n,hn⟩ := natural_rank g.proj
  refine ⟨n,?_⟩
  rw [← hn]
  have hl : 0 < l := by exact_mod_cast g.present
  constructor
  · rw [← g.gap]
    exact rank_lower g.symW g.proj g.pw (by rw [mul_assoc,g.proj.proj]) g.tr hl
      (g.reg.norm g.proj)
  intro a v q hq hu
  rw [← g.gap] at hu
  let c := r/l
  have h : c*l = r := div_mul_cancel₀ r hl.ne'
  have hc := g.lattice h (2*q) ints out rows
  have he := error_eq g.reg.symm (g.symMiddle _) (g.middle_action h) (2*q)
  unfold lossMatrix at hc
  rw [he,g.middle_norm h] at hc
  have hb : m*l*(l*(4*(t*c-3)*(4-t*c))) ≤
      ((2*q)^2+4*(s:ℚ))*((s:ℚ)*(r-P.trace)) -
      4*(2*q)*(X*(middle L X P c*middle L X P c)).trace := by
    by_cases w : 0 ≤ l*(4*(t*c-3)*(4-t*c))
    · exact (mul_le_mul_of_nonneg_right big w).trans hc
    have nw := matrix_length (lossMatrix L X P c (2*q))
    unfold lossMatrix at nw
    rw [he,g.middle_norm h] at nw
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg mw hl.le) (le_of_not_ge w)).trans nw
  have e : m*l*(l*(4*(t*c-3)*(4-t*c))) = 4*m*(t*r-3*l)*(4*l-t*r) := by
    conv_rhs => rw [← h]
    ring
  rw [e] at hb
  have h1 := g.both_cubes h pos
  have h2 := g.residual_bound short hu
  unfold deficit coeff
  rw [← g.gap]
  linarith only [hb,mul_nonneg hq h1,mul_le_mul_of_nonneg_left h2 hq]

end Stage
#print axioms Stage.test_rank
end Bounds558.Trace
