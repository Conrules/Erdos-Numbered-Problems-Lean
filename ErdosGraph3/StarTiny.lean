import ErdosGraph3.StarRemove
import ErdosGraph3.StarMoment

/-!
# Defect zero or one

The identity plus the defect matrix, after scaling, is
a projection. Its product with the adjacency matrix has
zero trace. This gives a short common obstruction at
defects zero and one, which we will use next to defect two.
-/

noncomputable section
namespace Bounds552
open SimpleGraph Finset Matrix
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m r : ℕ}

theorem tiny_square {H : SimpleGraph V} [DecidableRel H.Adj]
    (reg : ∀ v, H.degree v = r) (small : r ≤ 1) :
    M H * M H = (r:ℝ) • (1 : Matrix V V ℝ) := by
  ext x y
  by_cases e : x = y
  · subst y
    rw [M,H.adjMatrix_mul_self_apply_self,reg,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,mul_one]
  have a : H.neighborFinset x ∩ H.neighborFinset y = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    rw [mem_inter,mem_neighborFinset,mem_neighborFinset] at hz
    have b : #(H.neighborFinset z) ≤ 1 := by rw [card_neighborFinset_eq_degree,reg]; exact small
    exact e ((card_le_one_iff.mp b) ((H.mem_neighborFinset _ _).mpr hz.1.symm)
      ((H.mem_neighborFinset _ _).mpr hz.2.symm))
  rw [counts,a,card_empty,Nat.cast_zero,Matrix.smul_apply,Matrix.one_apply_ne e,smul_zero]

theorem tiny_scale {H : SimpleGraph V} [DecidableRel H.Adj]
    (reg : ∀ v, H.degree v = r) (small : r ≤ 1) : (r:ℝ) • M H = M H := by
  rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
  · ext i j
    have n : ¬ H.Adj i j := by
      intro a
      have e := card_pos.mpr ⟨j,(H.mem_neighborFinset _ _).mpr a⟩
      rw [card_neighborFinset_eq_degree,reg] at e
      omega
    simp [M,n]
  · simp

theorem Near.tiny_first (h : Near G m r) (large : r < m) (small : r ≤ 1) : first G = 0 := by
  rw [first_eq]
  refine sum_eq_zero fun x _ => ?_
  obtain ⟨y,a,b⟩ := h.lighter large x
  obtain ⟨i,u⟩ := h.parity x
  obtain ⟨j,v⟩ := h.parity y
  have z := h.local_bound a b
  exact_mod_cast (show #(unpaired G x) = 0 by omega)

theorem Near.tiny (h : Near G m r) (large : r < m) (small : r ≤ 1) :
    (m:ℤ)-r ∣ ((r:ℤ)+1)^2 := by
  let D := M (gap G)
  let E := 1+D
  have a : D*D = (r:ℝ) • (1 : Matrix V V ℝ) := tiny_square h.missing small
  have b : (r:ℝ) • D = D := tiny_scale h.missing small
  have u : D*E = (r:ℝ) • E := by
    unfold E
    rw [mul_add,Matrix.mul_one,a,smul_add,b,add_comm]
  apply Two.projection_divisibility (E := E) (u := (r:ℝ)+1) h large (by positivity)
  · change (1+D)*E = _
    rw [add_mul,Matrix.one_mul,u,add_smul,one_smul,add_comm]
  · exact (Commute.one_left _).add_left (show Commute D (M G) from h.commute.symm)
  · unfold E D
    rw [mul_add,Matrix.mul_one,ones_left h.missing,add_smul,one_smul,add_comm]
  · unfold E D
    rw [add_mul,Matrix.one_mul,ones_right h.missing,add_smul,one_smul,add_comm]
  · exact u
  · unfold E D
    have v := h.tiny_first large small
    unfold first at v
    rw [mul_add,Matrix.mul_one,trace_add,v]
    simp [M,Matrix.trace]

theorem Near.impossible_tiny (h : Near G m r) (large : 6 ≤ m) (small : r ≤ 1) : False := by
  have u := h.tiny (by omega) small
  have e : (0:ℤ) < ((r:ℤ)+1)^2 := by positivity
  have t := Int.le_of_dvd e u
  rcases show r = 0 ∨ r = 1 by omega with rfl|rfl <;> norm_num at t <;> omega

#print axioms Near.impossible_tiny
end Bounds552
