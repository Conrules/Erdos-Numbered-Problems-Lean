import ErdosGraph3.StarGap
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Real.Basic

/-!
# The adjacency matrix and its defect

Write J for the all-ones matrix. The defect D counts missing pairs,
so A A + D = m I + J. In particular A and D commute.
-/

noncomputable section
namespace Bounds552
open Finset SimpleGraph Matrix
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {m r : ℕ} {x y : V}

abbrev M (G : SimpleGraph V) [DecidableRel G.Adj] := G.adjMatrix ℝ
def J (V : Type) : Matrix V V ℝ := Matrix.of (fun _ _ => 1)
@[simp] theorem J_apply (x y : V) : J V x y = 1 := rfl

variable [Fintype V] [DecidableRel G.Adj]

theorem ones_left (h : ∀ x, G.degree x = m) : J V * M G = (m : ℝ) • J V := by
  ext x y
  rw [M,G.mul_adjMatrix_apply]
  simp [h]

theorem ones_right (h : ∀ x, G.degree x = m) : M G * J V = (m : ℝ) • J V := by
  ext x y
  rw [M,G.adjMatrix_mul_apply]
  simp [h]

theorem ones_sq : J V * J V = (Fintype.card V : ℝ) • J V := by
  ext i j
  simp [Matrix.mul_apply]

theorem trace_J : (J V).trace = (Fintype.card V : ℝ) := by
  simp [Matrix.trace]

theorem counts (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V) :
    (M G * M H) x y = (#(G.neighborFinset x ∩ H.neighborFinset y) : ℝ) := by
  rw [M,M,G.adjMatrix_mul_apply]
  have a : (G.neighborFinset x).filter (fun z => H.Adj z y) =
      G.neighborFinset x ∩ H.neighborFinset y := by
    ext z
    simp only [mem_filter,mem_inter,mem_neighborFinset,H.adj_comm z y]
  simp only [adjMatrix_apply,← sum_filter,a,sum_const,nsmul_eq_mul,mul_one]

theorem Thin.common (h : Thin G) (xy : x ≠ y) :
    (M G * M G) x y + M (gap G) x y = 1 := by
  rw [counts,M,adjMatrix_apply]
  by_cases a : (gap G).Adj x y
  · have e : G.neighborFinset x ∩ G.neighborFinset y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      rw [mem_inter,mem_neighborFinset,mem_neighborFinset] at hz
      exact (gap_iff.mp a).2 z hz.1 hz.2
    simp [e,a]
  rw [if_neg a]
  rw [gap_iff] at a
  push Not at a
  obtain ⟨z,u,v⟩ := a xy
  have e : G.neighborFinset x ∩ G.neighborFinset y = {z} := by
    ext w
    rw [mem_inter,mem_neighborFinset,mem_neighborFinset,mem_singleton]
    exact ⟨fun g => h xy g.1 g.2 u v,by rintro rfl; exact ⟨u,v⟩⟩
  simp [e]

theorem Near.sq [DecidableEq V] (h : Near G m r) :
    M G * M G + M (gap G) = (m : ℝ) • (1 : Matrix V V ℝ) + J V := by
  ext x y
  rw [Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,J_apply]
  by_cases e : x = y
  · subst y
    rw [M,G.adjMatrix_mul_self_apply_self,h.red]
    simp [M]
  simpa [e] using h.thin.common e

theorem Near.commute (h : Near G m r) :
    M G * M (gap G) = M (gap G) * M G := by
  have e := eq_sub_of_add_eq' h.sq
  rw [e,mul_sub,sub_mul,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,ones_left h.red,ones_right h.red,mul_assoc]

#print axioms Near.sq
#print axioms Near.commute
end Bounds552
