import ErdosGraph3.StarRanks
import ErdosGraph3.StarMatrix

/-!
# Removing the constant vector

Scale the cycle sum to a projection and subtract the
rank-one projection onto constants. On the remainder,
the square of the adjacency matrix is m-r times the identity.
-/

noncomputable section
namespace Bounds552.Two
open Matrix SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m r : ℕ} {L E : Matrix V V ℝ} {u : ℝ}

theorem remove_one (h : Near G m r) (large : r < m)
    (proj : L*L = L) (c : Commute L (M G))
    (f : J V*L = J V) (g : L*J V = J V)
    (b : M (gap G)*L = (r:ℝ) • L) (z : (M G*L).trace = 0) :
    (m:ℤ)-r ∣ ((r:ℤ)+1)^2 := by
  let N := (Fintype.card V : ℝ)
  have n : 0 < N := by unfold N; rw [h.size]; positivity
  let S := N⁻¹ • J V
  have ss : S*S = S := by
    unfold S
    rw [Matrix.smul_mul,Matrix.mul_smul,ones_sq,← show N = (Fintype.card V:ℝ) from rfl,
      inv_smul_smul₀ n.ne']
  have js : J V*S = J V := by
    unfold S
    rw [Matrix.mul_smul,ones_sq,← show N = (Fintype.card V:ℝ) from rfl,inv_smul_smul₀ n.ne']
  have sj : S*L = S := by unfold S; rw [Matrix.smul_mul,f]
  have ls : L*S = S := by unfold S; rw [Matrix.mul_smul,g]
  have sc : Commute S (M G) := by
    have p : Commute (J V) (M G) := (ones_left h.red).trans (ones_right h.red).symm
    exact p.smul_left _
  have t : (M G * S).trace = (m:ℝ)+1 := by
    unfold S
    rw [Matrix.mul_smul,ones_right h.red,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
      trace_J,← show N = (Fintype.card V:ℝ) from rfl,Nat.cast_add,Nat.cast_one]
    field_simp
  have u : M (gap G) * S = (r:ℝ) • S := by
    unfold S
    rw [Matrix.mul_smul,ones_right h.missing,smul_comm]
  apply rank_divisibility (A := M G) (P := L-S) large _ (c.sub_left sc)
  · rw [eq_sub_of_add_eq h.sq,sub_mul,add_mul,Matrix.smul_mul,Matrix.one_mul,
      mul_sub (J V),f,js,sub_self,add_zero,mul_sub,b,u,sub_smul,smul_sub (r:ℝ)]
  · rw [mul_sub,trace_sub,t,z,zero_sub]
  · rw [sub_mul,mul_sub,mul_sub,proj,ls,sj,ss,sub_self,sub_zero]

theorem projection_divisibility (h : Near G m r) (large : r < m)
    (pos : 0 < u) (proj : E*E = u • E) (c : Commute E (M G))
    (f : J V*E = u • J V) (g : E*J V = u • J V)
    (b : M (gap G)*E = (r:ℝ) • E) (z : (M G*E).trace = 0) :
    (m:ℤ)-r ∣ ((r:ℤ)+1)^2 := by
  apply remove_one (L := u⁻¹ • E) h large _ (c.smul_left _)
  · rw [Matrix.mul_smul,f,inv_smul_smul₀ pos.ne']
  · rw [Matrix.smul_mul,g,inv_smul_smul₀ pos.ne']
  · rw [Matrix.mul_smul,b,smul_comm]
  · rw [Matrix.mul_smul,trace_smul,z,smul_zero]
  · rw [Matrix.smul_mul,Matrix.mul_smul,proj,inv_smul_smul₀ pos.ne']

theorem projection_nine (h : Near G m 2) (large : 2 < m)
    (pos : 0 < u) (proj : E*E = u • E) (c : Commute E (M G))
    (f : J V*E = u • J V) (g : E*J V = u • J V)
    (b : M (gap G)*E = E+E) (z : (M G*E).trace = 0) :
    (m:ℤ)-2 ∣ 9 := by
  have a := projection_divisibility h large pos proj c f g (by simpa only
    [Nat.cast_ofNat,two_smul] using b) z
  norm_num at a
  exact a

#print axioms projection_divisibility
#print axioms projection_nine
end Bounds552.Two
