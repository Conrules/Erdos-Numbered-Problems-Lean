import ErdosGraph3.StarPermutation

/-!
# A forbidden shift on odd cycles

If the rotation p has odd period, take q with q^2 = p and
r with r^2 = q, both powers of p. Commutation with the sum
of the two r-steps propagates any red q-edge by one r-step.
Two applications produce a common neighbour for a pair in
the defect graph.
-/

noncomputable section
namespace Bounds552.Two
open SimpleGraph Equiv Matrix
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : ZMat V} {p q r : Perm V} {l : ℕ}

theorem power_comm (c : Commute A ((steps p).w 1)) (n : ℕ) :
    Commute A ((steps (p^n)).w 1) := by
  rw [w_pm,pow_one,← w_pm]
  exact (steps p).step_comm c n

theorem double_matrix (e : q^2 = p) : (steps p).w 1 = (steps q).w 2 := by
  rw [w_pm,w_pm,e,pow_one]

theorem half_rotation (per : p^(2*l+1) = 1) (c : Commute A ((steps p).w 1)) :
    ∃ q : Perm V, q^2 = p ∧ q^(2*l+1) = 1 ∧ Commute A ((steps q).w 1) := by
  refine ⟨p^(l+1),?_,?_,power_comm c _⟩
  · rw [← pow_mul,show (l+1)*2 = 2*l+1+1 by omega,pow_succ,per,one_mul]
  · rw [← pow_mul,mul_comm,pow_mul,per,one_pow]

theorem propagate (c : Commute (adj G) ((steps r).w 1)) (x : V) :
    G.Adj x (r (r x)) → G.Adj (r x) (r (r (r x))) := by
  have e := congrArg (fun M : ZMat V => M (r x) (r (r x))) c.eq
  rw [w_pm,pow_one,mul_add,add_mul] at e
  simp only [Matrix.add_apply,pm_left,pm_right,Perm.inv_def,Equiv.symm_symm,
    Equiv.symm_apply_apply,adj,adjMatrix_apply,G.loopless.irrefl,if_false,zero_add] at e
  intro h
  by_contra no
  simp [h,no] at e

theorem no_half (e : Rotation (gap G) p) (u : q^2 = p) (v : r^2 = q)
    (c : Commute (adj G) ((steps r).w 1)) (x : V) : ¬ G.Adj x (q x) := by
  have w (y : V) : q y = r (r y) := by rw [← v,pow_two,Perm.mul_apply]
  have b : (gap G).Adj x (q (q x)) := by
    apply (e.1 _ _).mpr
    left
    rw [← u,pow_two,Perm.mul_apply]
  intro a
  apply (gap_iff.mp b).2 (q x) a
  rw [w x] at a ⊢
  rw [w]
  exact (propagate c _ (propagate c _ a)).symm

theorem trace_single (q : Perm V) (no : ∀ x, ¬ G.Adj x (q x)) :
    (adj G * (steps q).w 1).trace = 0 := by
  rw [w_pm,pow_one,mul_add,Matrix.trace]
  apply Finset.sum_eq_zero
  intro x _
  have a : ¬ G.Adj x (q.symm x) := by
    intro z
    apply no (q.symm x)
    rwa [Equiv.apply_symm_apply,G.adj_comm]
  rw [diag_apply,Matrix.add_apply,pm_right,pm_right,Perm.inv_def,Equiv.symm_symm]
  simp [adj,no x,a]

#print axioms no_half
#print axioms trace_single
end Bounds552.Two
