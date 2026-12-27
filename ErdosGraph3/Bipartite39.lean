import ErdosGraph3.BipartiteRemainder

/-!
# R₃(K(2,5)) ≤ 39

Every simple graph of order 39 with at least 247 edges contains
K(2,5). With three colours one class has at least this many edges.
Here t(k−1)+1=9, so the earlier nonsquare argument is inapplicable.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t b : ℕ} {H : Finset V}

omit [Fintype V] in
theorem qsym (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    G.adjMatrix ℚ j i = G.adjMatrix ℚ i j := by
  simp [adjMatrix_apply,G.adj_comm j i]

omit [Fintype V] in
theorem qbits (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    G.adjMatrix ℚ i j = 0 ∨ G.adjMatrix ℚ i j = 1 := by
  by_cases a : G.Adj i j <;> simp [adjMatrix_apply,a]

theorem qrow (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (i : V) :
    ∑ j : ↥S, G.adjMatrix ℚ i j = (hit G S i:ℚ) := by
  rw [← sum_subtype S (fun _ => Iff.rfl) (fun j => G.adjMatrix ℚ i j),hit_sum]
  simp [adjMatrix_apply]

theorem qsplit (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (i j : ↥(Hᶜ)) :
    ((blockY G H)ᵀ * blockY G H) i j + (blockB G H * blockB G H) i j =
      (co G i j:ℚ) := by
  let A := G.adjMatrix ℚ
  change (∑ x : ↥H, A x i * A x j) + (∑ x : ↥(Hᶜ), A i x * A x j) = _
  have r (x : ↥H) (_ : x ∈ univ) : A x i * A x j = A i x * A x j := by
    rw [show A x i = A i x from qsym G _ _]
  rw [sum_congr rfl r,← sum_subtype H (fun _ => Iff.rfl) (fun x => A i x * A x j),
    ← sum_subtype Hᶜ (fun _ => Iff.rfl) (fun x => A i x * A x j),sum_add_sum_compl,
    ← Matrix.mul_apply]
  exact qcount _ _ _

namespace Frame
variable (w : Frame G 2 4 0 H)
include w

theorem entry_low (i j : ↥(Hᶜ)) :
    blockE G 2 4 H i j = (lack G 2 4 i j:ℚ)-1 := by
  simp [blockE,raw,residue,w.drop_eq,mem_compl.mp i.property,mem_compl.mp j.property]

theorem gram39 : (blockY G H)ᵀ * blockY G H + blockB G H * blockB G H +
    blockE G 2 4 H = (9:ℚ) • (1 : Matrix ↥(Hᶜ) ↥(Hᶜ) ℚ) +
      (3:ℚ) • Trace.J ↥(Hᶜ) := by
  ext i j
  rw [Matrix.add_apply,Matrix.add_apply,qsplit,w.entry_low,Matrix.add_apply,
    Matrix.smul_apply,Matrix.smul_apply,Trace.J_entry,Matrix.one_apply,
    smul_eq_mul,smul_eq_mul]
  have a := congrArg (Nat.cast : ℕ → ℚ) (w.entry i j)
  by_cases u : i = j
  · subst j
    norm_num at a ⊢
    linarith only [a]
  have v : i.val ≠ j.val := fun e => u (Subtype.ext e)
  rw [if_neg u]
  norm_num [v] at a
  linarith only [a]

theorem panel : Thirteen.Panel (blockB G H) (blockE G 2 4 H) (blockY G H) := by
  refine ⟨?_,?_,?_,?_,fun i j => qbits G i j,fun i j => qbits G i j,?_,?_,?_,
    w.e_vanish,?_,w.be,w.ye,w.gram39,w.e_ne⟩
  · rw [Fintype.card_coe]
    exact w.card_low
  · rw [Fintype.card_coe,w.card]
    rfl
  · ext i j; exact qsym G i j
  · ext i j; exact raw_swap G 2 4 i j
  · intro i
    change ∑ j : ↥(Hᶜ), G.adjMatrix ℚ i j = 4
    rw [qrow,show hit G Hᶜ i = 4 by simpa using w.equitable i]
    norm_num
  · intro i
    change ∑ j : ↥H, G.adjMatrix ℚ j i = 8
    simp_rw [qsym G i]
    rw [qrow,w.low_hits (mem_compl.mp i.property)]
    norm_num
  · intro i
    rw [w.entry_low]
    simp [lack,w.drop_eq,mem_compl.mp i.property]
  · intro i j
    refine ⟨(lack G 2 4 i j:ℤ)-1,?_,by omega⟩
    rw [w.entry_low]
    push_cast
    rfl

end Frame

theorem Dense.no39 (h : Dense G 2 4) : False := by
  obtain ⟨H,b,w⟩ := h.frame
  have a := sum_congr (s₁ := univ) rfl fun i _ => w.deg_drop i
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,h.order,
    G.sum_degrees_eq_twice_card_edges] at a
  have f := w.sum_drop
  have e := w.extra
  norm_num [top,size] at a f
  have z : b = 0 := by omega
  subst b
  exact w.panel.impossible

theorem force39 (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : Fintype.card V = 39) (e : 247 ≤ #G.edgeFinset) :
    completeBipartiteGraph (Fin 2) (Fin 5) ⊑ G := by
  by_contra no
  apply Dense.no39 (G := G)
  refine ⟨by decide,by decide,by decide,n,?_,fun _ _ h =>
    Nat.le_of_not_lt fun d => no (biclique G h d)⟩
  rw [G.sum_degrees_eq_twice_card_edges]
  change 39*13 ≤ 2*#G.edgeFinset + 13
  omega

end Bounds558.Extremal

namespace Bounds558

theorem three_five : Forces 3 2 5 39 :=
  Extremal.uniform (m := 2) (t := 4) (by decide) (by decide)
    fun _ _ h => h.no39

#print axioms Extremal.Frame.panel
#print axioms Extremal.force39
#print axioms three_five
end Bounds558
