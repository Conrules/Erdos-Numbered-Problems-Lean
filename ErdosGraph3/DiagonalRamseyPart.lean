import ErdosGraph3.DiagonalCopy
import ErdosGraph3.JoinThetaEight
import ErdosGraph3.Q3Ramsey

/-!
# Using the sharp cube estimate in the Ramsey transfer

The forbidden red graph may be the cube with a diagonal.
The proof keeps at least half the vertices with induced
maximum degree controlled by a free positive parameter p.
-/

noncomputable section
namespace Bounds567.Diagonal
open Finset SimpleGraph Real Bounds567.Packing Bounds766.Join
open Bounds766.Squares
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {N d : ℕ} {r p : ℝ}

lemma in_pair : cone 2 0 ⊑ completePair 4 4 := by
  let u : Fin 4 ↪ Fin 4 ⊕ Fin 4 := ⟨Sum.inl,Sum.inl_injective⟩
  let v : Fin 4 ↪ Fin 4 ⊕ Fin 4 := ⟨Sum.inr,Sum.inr_injective⟩
  apply Bounds766.Diagonal.Grid.contained (u := u) (v := v)
  constructor
  · intro i j e
    cases e
  · intro i j _
    simp [u,v,completePair,completeBipartiteGraph]
  simp [u,v,completePair,completeBipartiteGraph]

lemma average (h : ¬cone 2 0 ⊑ G) (one : 1 ≤ r) (sz : (Fintype.card V:ℝ) = r^120) :
    (∑ x, (deg G univ x:ℝ)) ≤ 1149/1000*r^192 + 50*r^176 := by
  have e : ∑ x, (deg G univ x:ℝ) = 2*(G.edgeSet.ncard:ℝ) := by
    change ∑ x, (D G x:ℝ) = _
    exact_mod_cast total_degree G
  rw [e]
  exact diagonal_estimate h one sz

theorem select (eq : Fintype.card V = N) (hp : 0 < p)
    (h : p * (∑ x, (deg G univ x:ℝ)) ≤ 2*N*N) :
    ∃ B : Finset V, N ≤ 2*#B ∧ ∀ v ∈ B, p*(deg G B v:ℝ) ≤ 4*N := by
  let f (v : V) := p*(deg G univ v:ℝ)
  let B := univ.filter fun v => f v ≤ 4*N
  let T := univ.filter fun v => ¬f v ≤ 4*N
  have size : #B + #T = N := by
    rw [← eq,← card_univ]
    exact card_filter_add_card_filter_not _
  have u : (#T:ℝ)*(4*N) ≤ 2*N*N := by
    calc
      _ = ∑ _ ∈ T, (4*(N:ℝ)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, f x := sum_le_sum fun _ a => le_of_not_ge (mem_filter.mp a).2
      _ ≤ ∑ x, f x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        mul_nonneg hp.le (Nat.cast_nonneg _)
      _ ≤ _ := by simpa only [f,Finset.mul_sum] using h
  have t : 2*#T ≤ N := by
    by_cases z : N = 0
    · omega
    have b : 2*(#T:ℝ) ≤ N := by
      apply (mul_le_mul_iff_left₀ (by positivity : 0 < (N:ℝ))).mp
      linarith only [u]
    exact_mod_cast b
  exact ⟨B,by omega,fun v a => (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (deg_mono G (subset_univ B) v)) hp.le).trans (mem_filter.mp a).2⟩

#print axioms in_pair
#print axioms average
#print axioms select
end Bounds567.Diagonal
