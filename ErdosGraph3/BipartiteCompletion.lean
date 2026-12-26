import ErdosGraph3.BipartiteParity
import ErdosGraph3.BipartiteTrace

/-!
# Completing the graph by one vertex

Once the residual matrix and b are zero, adjoin a single new
vertex adjacent to every low vertex. This gives a symmetric
zero-diagonal matrix with all row sums d and all off-diagonal
codegrees t. The trace obstruction rules this out.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset Matrix
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t : ℕ} {S T : Finset V} {x y z : V}
variable {H : Finset V} {b : ℕ}

def plus (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) :
    Matrix (Option V) (Option V) ℝ :=
  Matrix.of fun x y => match x,y with
  | none,none => 0
  | some i,none => drop G m t i
  | none,some j => drop G m t j
  | some i,some j => adj G i j

omit [Fintype V] in
theorem adj_symm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    adj G x y = adj G y x := by simp [adj,adjMatrix_apply,G.adj_comm x y]

theorem plus_symm (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) (x y : Option V) :
    plus G m t x y = plus G m t y x := by
  cases x <;> cases y <;> first | rfl | exact adj_symm G _ _

theorem plus_trace (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) :
    (plus G m t).trace = 0 := by
  simp [Matrix.trace,Fintype.sum_option,plus,adj]

theorem Frame.plus_reg (h : Frame G m t 0 H) (x : Option V) :
    ∑ y, plus G m t x y = top m t := by
  rw [Fintype.sum_option]
  cases x with
  | none =>
    change 0 + (∑ y, (drop G m t y:ℝ)) = _
    rw [zero_add,← Nat.cast_sum]
    exact congrArg Nat.cast (show ∑ y, drop G m t y = top m t from h.sum_drop)
  | some x =>
    change (drop G m t x:ℝ) + (∑ y, adj G x y) = _
    have r : ∑ y, adj G x y = (G.degree x:ℝ) := by
      have e : univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
      simp only [adj,adjMatrix_apply,← sum_filter,e,sum_const,nsmul_eq_mul,mul_one,
        card_neighborFinset_eq_degree]
    rw [r,add_comm,← Nat.cast_add,h.deg_drop]

theorem Frame.cross (h : Frame G m t 0 H) (x : V) :
    ∑ y, adj G x y * (drop G m t y:ℝ) = t := by
  have e : univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
  have a : ∑ y ∈ G.neighborFinset x, drop G m t y = hit G Hᶜ x := by
    simp_rw [h.drop_eq,mark_count]
  have u : hit G Hᶜ x = t := by simpa using h.equitable x
  simp only [adj,adjMatrix_apply,ite_mul,one_mul,zero_mul,← sum_filter,e,← Nat.cast_sum,a,u]

theorem Frame.plus_sq (h : Frame G m t 0 H) (z : rem G m t = 0) :
    plus G m t * plus G m t = ((top m t:ℝ) - t) • (1 : Matrix (Option V) (Option V) ℝ) +
      (t:ℝ) • Bounds552.J (Option V) := by
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_option,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,Matrix.one_apply,Bounds552.J_apply,mul_one]
  have p (x : V) : (drop G m t x:ℝ) * drop G m t x = drop G m t x := by
    by_cases a : x ∈ H <;> simp [h.drop_eq,a]
  cases x <;> cases y
  · change (0:ℝ) * 0 + (∑ x, (drop G m t x:ℝ) * drop G m t x) = _
    simp only [p,← Nat.cast_sum,show ∑ y, drop G m t y = top m t from h.sum_drop,
      zero_mul,zero_add,if_true,mul_one,sub_add_cancel]
  · rename_i y
    change (0:ℝ) * drop G m t y + (∑ x, (drop G m t x:ℝ) * adj G x y) = _
    have a : ∑ x, (drop G m t x:ℝ) * adj G x y = t := by
      rw [← h.cross y]
      exact sum_congr rfl fun i _ => by rw [adj_symm G i y,mul_comm]
    rw [a]
    simp
  · rename_i x
    change (drop G m t x:ℝ) * 0 + (∑ y, adj G x y * (drop G m t y:ℝ)) = _
    rw [h.cross]
    simp
  · rename_i x y
    change (drop G m t x:ℝ) * drop G m t y + (adj G * adj G) x y = _
    have a := h.square
    rw [z,add_zero] at a
    rw [a,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
      fill,Matrix.of_apply]
    simp only [Option.some.injEq,top]
    push_cast
    ring

theorem Dense.impossible (h : Dense G m t) (range : t ≤ m) : False := by
  obtain ⟨H,b,w⟩ := h.frame
  have f : t^2 ≤ t*m := by rw [sq]; exact Nat.mul_le_mul_left t range
  have z := w.eliminate (by omega)
  have e := w.no_extra z
  subst b
  exact trace_obstruction (d := top m t) h.pos (by unfold top; omega)
    (plus_trace G m t) (plus_symm G m t) w.plus_reg (w.plus_sq z)

#print axioms Dense.impossible
end Bounds558.Extremal
