import ErdosGraph3.CubeHostTotals

/-!
# An extremal bound with a stability term

For arbitrary cube-free subgraphs supported on the relation,
the sum of the surpluses is bounded by twice the edge
deficit from the optimum. The estimate allows irregular
degrees. Three off-diagonal neighbours at each base point
suffice.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {V U : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
  {f : V → U} {i j k l : U} {a b c x y z : V}

variable [Fintype U] {S : Finset U} {R : U → U → Prop}
  {n q d : ℕ}

theorem stability (deg : ∀ i, 3 + mark R i i ≤ count R i)
    (sym : ∀ ⦃i j⦄, R i j → R j i) (H : Supported G f S R) (no : ¬Q3 ⊑ G) :
    2*G.edgeSet.ncard + bill R S + (∑ i, surplus G f R i) ≤
      4*(∑ i, count R i) + 4*(∑ i ∈ S, count R i) := by
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => price H sym no i j
  have b := sum_le_sum (s := univ) fun i _ => balanced G f deg i
  simp only [sum_add_distrib,total_blocks,total_volume] at h
  rw [sum_comm (f := fun i j => debit G f R j i),
      sum_comm (f := fun i j => credit G f j i)] at h
  rw [sum_add_distrib] at b
  unfold bill
  omega

theorem bound (deg : ∀ i, 3 + mark R i i ≤ count R i)
    (sym : ∀ ⦃i j⦄, R i j → R j i) (H : Supported G f S R) (no : ¬Q3 ⊑ G) :
    2*G.edgeSet.ncard + bill R S ≤ 4*(∑ i, count R i) + 4*(∑ i ∈ S, count R i) := by
  have h := stability deg sym H no
  omega

lemma degrees (min : 4 ≤ d) (reg : ∀ i, count R i = d) (i : U) :
    3 + mark R i i ≤ count R i := by
  rw [reg,mark]
  split <;> omega

theorem regular_bound (min : 4 ≤ d) (reg : ∀ i, count R i = d)
    (sym : ∀ ⦃i j⦄, R i j → R j i) (H : Supported G f S R) (no : ¬Q3 ⊑ G) :
    2*G.edgeSet.ncard + 2*loops R + insideSum R S ≤
      4*Fintype.card U*d + 4*#S*d + selectedLoops R S := by
  have h := bound (degrees min reg) sym H no
  simp only [reg,sum_const,smul_eq_mul,card_univ] at h
  linarith only [h,bill_eq R S]

theorem no_weak (min : ∀ i, 4 + mark R i i ≤ count R i)
    (sym : ∀ ⦃i j⦄, R i j → R j i) (H : Supported G f S R) (no : ¬Q3 ⊑ G)
    (opt : 4*(∑ i, count R i) + 4*(∑ i ∈ S, count R i) ≤
      2*G.edgeSet.ncard + bill R S) (i : U) : ¬ Weak G f i := by
  have b := stability (fun x => Nat.le_trans (by omega) (min x)) sym H no
  have e := single_le_sum (f := surplus G f R) (fun _ _ => Nat.zero_le _) (mem_univ i)
  intro t
  have z : 1 ≤ surplus G f R i := by
    rw [surplus,if_pos t]
    have h := min i
    omega
  omega

theorem no_heavy (min : ∀ i, 4 + mark R i i ≤ count R i)
    (sym : ∀ ⦃i j⦄, R i j → R j i) (H : Supported G f S R) (no : ¬Q3 ⊑ G)
    (opt : 4*(∑ i, count R i) + 4*(∑ i ∈ S, count R i) ≤
      2*G.edgeSet.ncard + bill R S) (i j : U) : ¬ Heavy G f i j := by
  intro t
  have b := no_weak min sym H no opt
  have p : 2 < #(witnesses G f i) := lt_of_not_ge fun e => b i ⟨⟨j,t⟩,e⟩
  have q : 2 < #(witnesses G f j) := lt_of_not_ge fun e => b j ⟨⟨i,t.swap⟩,e⟩
  exact (Nat.not_le.mpr t.2.2.2) (active_block no t.1 t.2.1 t.2.2.1 p q)

#print axioms stability
#print axioms bound
#print axioms regular_bound
#print axioms no_heavy
end Bounds576.Host
