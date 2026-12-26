import ErdosGraph3.BipartiteRestricted
import ErdosGraph3.BipartitePartition
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Bordering without eliminating the residual

Work over the rationals. Add a last row and column equal
to the low-class indicator, with b in the corner. The new
matrix X is regular of row sum d and trace b. The equation
for X^2 still includes the residual E on the low class.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset Matrix
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t : ℕ} {S T : Finset V} {x y z : V}
variable {H : Finset V} {b : ℕ}

def border (G : SimpleGraph V) [DecidableRel G.Adj] (m t b : ℕ) :
    Matrix (Option V) (Option V) ℚ :=
  Matrix.of fun x y => match x,y with
  | none,none => b
  | some i,none => drop G m t i
  | none,some j => drop G m t j
  | some i,some j => G.adjMatrix ℚ i j

def residue (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) :
    Matrix (Option V) (Option V) ℚ :=
  Matrix.of fun x y => match x,y with
  | some i,some j => (lack G m t i j : ℚ) - drop G m t i * (drop G m t j : ℚ)
  | _,_ => 0

theorem border_symm (G : SimpleGraph V) [DecidableRel G.Adj] (m t b : ℕ) :
    (border G m t b)ᵀ = border G m t b := by
  ext i j
  cases i <;> cases j <;> try rfl
  rename_i x y
  simp [border,adjMatrix_apply,G.adj_comm x y]

theorem residue_symm (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) :
    (residue G m t)ᵀ = residue G m t := by
  ext i j
  cases i <;> cases j <;> try rfl
  rename_i x y
  by_cases a : x = y
  · subst y; rfl
  simp only [transpose_apply,residue,Matrix.of_apply,lack,if_neg a,if_neg (Ne.symm a),
    co_comm G x y,mul_comm]

theorem border_trace (G : SimpleGraph V) [DecidableRel G.Adj] (m t b : ℕ) :
    (border G m t b).trace = b := by
  simp [Matrix.trace,Fintype.sum_option,border]

theorem Frame.residue_vanish (h : Frame G m t b H) (x : Option V) :
    ∑ y, residue G m t x y = 0 := by
  cases x with
  | none => simp [residue]
  | some i =>
    have u : ∑ y, drop G m t y = #Hᶜ := Nat.add_right_cancel (h.sum_drop.trans h.card_low.symm)
    simp only [Fintype.sum_option,residue,Matrix.of_apply,zero_add,sum_sub_distrib,← mul_sum]
    rw [← Nat.cast_sum,← Nat.cast_sum,u]
    change (loss G m t i : ℚ) - _ = _
    rw [h.sum_lack,Nat.cast_mul,sub_self]

theorem Frame.residue_trace (h : Frame G m t b H) : (residue G m t).trace = 0 := by
  refine sum_eq_zero fun i _ => ?_
  change residue G m t i i = 0
  cases i with
  | none => rfl
  | some i => by_cases a : i ∈ H <;> simp [residue,lack,h.drop_eq,a]

theorem Frame.border_rows (h : Frame G m t b H) (i : Option V) :
    ∑ j, border G m t b i j = top m t := by
  rw [Fintype.sum_option]
  cases i with
  | none =>
    change (b:ℚ) + (∑ y, (drop G m t y:ℚ)) = _
    rw [← Nat.cast_sum,add_comm,← Nat.cast_add,h.sum_drop]
  | some x =>
    change (drop G m t x:ℚ) + (∑ y, G.adjMatrix ℚ x y) = _
    have r : ∑ y, G.adjMatrix ℚ x y = (G.degree x:ℚ) := by
      have e : univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
      simp only [adjMatrix_apply,← sum_filter,e,sum_const,nsmul_eq_mul,mul_one,
        card_neighborFinset_eq_degree]
    rw [r,add_comm,← Nat.cast_add,h.deg_drop]

theorem Frame.border_cross (h : Frame G m t b H) (x : V) :
    (drop G m t x:ℚ)*b + ∑ y, G.adjMatrix ℚ x y * (drop G m t y:ℚ) = t := by
  have e : univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
  have a : ∑ y ∈ G.neighborFinset x, drop G m t y = hit G Hᶜ x := by
    simp_rw [h.drop_eq,mark_count]
  rw [add_comm,mul_comm]
  simp only [adjMatrix_apply,ite_mul,one_mul,zero_mul,← sum_filter,e,← Nat.cast_sum,a,
    ← Nat.cast_mul,← Nat.cast_add,h.equitable]

theorem qcount (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    (G.adjMatrix ℚ * G.adjMatrix ℚ) i j = (co G i j:ℚ) := by
  rw [G.adjMatrix_mul_apply]
  have a : (G.neighborFinset i).filter (fun z => G.Adj z j) =
      G.neighborFinset i ∩ G.neighborFinset j := by
    ext z
    simp only [mem_filter,mem_inter,mem_neighborFinset,G.adj_comm z j]
  simp only [co,hit,adjMatrix_apply,← sum_filter,a,sum_const,nsmul_eq_mul,mul_one]

theorem Frame.border_square (h : Frame G m t b H) :
    border G m t b * border G m t b + residue G m t =
      ((t*m+1:ℕ):ℚ) • (1 : Matrix (Option V) (Option V) ℚ) +
        (t:ℚ) • Trace.J (Option V) := by
  ext x y
  rw [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_option,Matrix.add_apply,Matrix.smul_apply,
    Matrix.smul_apply,smul_eq_mul,smul_eq_mul,Matrix.one_apply,Trace.J_entry,mul_one]
  cases x <;> cases y
  · have a (x : V) : (drop G m t x:ℚ) * drop G m t x = drop G m t x := by
      by_cases u : x ∈ H <;> simp [h.drop_eq,u]
    have f : (b:ℚ)*b = b := by
      have := h.extra
      rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;> norm_num
    change (b:ℚ)*b + (∑ x, (drop G m t x:ℚ)*drop G m t x) + 0 = _
    simp only [a,← Nat.cast_sum,f,add_zero,if_true,mul_one]
    rw [add_comm,← Nat.cast_add,h.sum_drop]
    unfold top
    push_cast
    ring
  · rename_i j
    change (b:ℚ)*drop G m t j + (∑ i, (drop G m t i:ℚ)*G.adjMatrix ℚ i j) + 0 = _
    have v (i : V) (_ : i ∈ univ) : (drop G m t i:ℚ)*G.adjMatrix ℚ i j =
        G.adjMatrix ℚ j i*(drop G m t i:ℚ) := by
      rw [mul_comm]; simp [adjMatrix_apply,G.adj_comm i j]
    rw [sum_congr rfl v,mul_comm,h.border_cross]
    simp
  · rename_i i
    change (drop G m t i:ℚ)*b + (∑ j, G.adjMatrix ℚ i j * (drop G m t j:ℚ)) + 0 = _
    rw [h.border_cross]
    simp
  · rename_i i j
    change (drop G m t i:ℚ)*drop G m t j + (G.adjMatrix ℚ * G.adjMatrix ℚ) i j +
      ((lack G m t i j:ℚ)-drop G m t i*(drop G m t j:ℚ)) = _
    rw [qcount]
    have a := congrArg (Nat.cast : ℕ → ℚ) (h.entry i j)
    by_cases v : i = j <;> simp only [Option.some.injEq,v,if_true,if_false,Nat.cast_add,
      Nat.cast_zero] at a ⊢ <;> linarith only [a]

theorem Frame.regular (h : Frame G m t b H) :
    Trace.Regular (border G m t b) (residue G m t) (t*m+1) (top m t) t :=
  ⟨border_symm _ _ _ _,h.border_rows,residue_symm _ _ _,h.residue_vanish,h.residue_trace,
    h.border_square⟩

#print axioms Frame.regular
end Bounds558.Extremal
