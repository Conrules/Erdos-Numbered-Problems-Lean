import ErdosGraph3.RainbowEnergy

/-!
# Matrix estimates after deleting entries

M has nonnegative entries and common margin D. The retained matrix N
may be asymmetric and need not have constant margins. Symmetrize N
and restore just the missing row masses on the diagonal, preserving
the off-diagonal support in the underlying simple graph.
-/

noncomputable section
namespace Bounds811
open Finset SimpleGraph
open scoped Classical
variable {A : Type*} [Fintype A] {G : SimpleGraph A} {M N : A → A → ℝ} {D : ℝ}

def average (N : A → A → ℝ) (i j : A) : ℝ := (N i j + N j i)/2
def missing (M N : A → A → ℝ) : ℝ := ∑ i, ∑ j, (M i j-N i j)
def shortfall (D : ℝ) (N : A → A → ℝ) (i : A) : ℝ := D - ∑ j, average N i j
def restore (D : ℝ) (N : A → A → ℝ) (i j : A) : ℝ :=
  average N i j + if i = j then shortfall D N i else 0

omit [Fintype A] in
theorem average_nonneg (nn : ∀ i j, 0 ≤ N i j) (i j : A) :
    0 ≤ average N i j := div_nonneg (add_nonneg (nn i j) (nn j i)) (by norm_num)

theorem average_energy (N : A → A → ℝ) : energy (average N) ≤ energy N := by
  have a : 2*energy (average N) ≤ ∑ i, ∑ j, (N i j ^ 2 + N j i ^ 2) := by
    unfold energy
    simp_rw [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    unfold average
    linarith only [sq_nonneg (N i j-N j i)]
  have e : ∑ i, ∑ j, N j i ^ 2 = energy N := sum_comm
  simp only [sum_add_distrib,e] at a
  unfold energy at *
  linarith only [a]

theorem shortfall_pos (rows : ∀ i, ∑ j, M i j = D) (cols : ∀ j, ∑ i, M i j = D)
    (le : ∀ i j, N i j ≤ M i j) (i : A) : 0 ≤ shortfall D N i := by
  apply sub_nonneg.mpr
  have r := (sum_le_sum (s := univ) fun j _ => le i j).trans_eq (rows i)
  have c := (sum_le_sum (s := univ) fun j _ => le j i).trans_eq (cols i)
  unfold average
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
  linarith only [r,c]

theorem shortfall_sum (rows : ∀ i, ∑ j, M i j = D) (N : A → A → ℝ) :
    ∑ i, shortfall D N i = missing M N := by
  have e : ∑ i, ∑ j, N j i = ∑ i, ∑ j, N i j := sum_comm
  simp only [shortfall,average,missing,sum_sub_distrib,rows,div_eq_mul_inv,← sum_mul,sum_add_distrib,e]
  ring

theorem restore_symm (D : ℝ) (N : A → A → ℝ) (i j : A) :
    restore D N i j = restore D N j i := by
  by_cases e : i = j
  · rw [e]
  · simp [restore,average,e,Ne.symm e,add_comm]

theorem restore_rows (D : ℝ) (N : A → A → ℝ) (i : A) :
    ∑ j, restore D N i j = D := by
  simp [restore,shortfall,sum_add_distrib]

theorem restore_support (supp : Supported G N) (D : ℝ) :
    Supported G (restore D N) := by
  intro i j ne h
  by_contra bad
  have a : N i j = 0 := Classical.byContradiction fun b => bad (supp i j ne b)
  have b : N j i = 0 := Classical.byContradiction fun a => bad (supp j i ne.symm a).symm
  simp [restore,average,a,b,ne] at h

theorem restore_energy (rows : ∀ i, ∑ j, M i j = D) (cols : ∀ j, ∑ i, M i j = D)
    (nn : ∀ i j, 0 ≤ N i j) (le : ∀ i j, N i j ≤ M i j) :
    energy (restore D N) ≤ energy M + 2*D*missing M N := by
  have q : energy (average N) ≤ energy M :=
    (average_energy N).trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      pow_le_pow_left₀ (nn i j) (le i j) _)
  apply le_trans _ (add_le_add_left q (2*D*missing M N))
  rw [← shortfall_sum rows]
  unfold energy
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have sf := shortfall_pos rows cols le i
  have lo : average N i i ≤ ∑ j, average N i j :=
    single_le_sum (f := average N i) (fun j _ => average_nonneg nn i j) (mem_univ i)
  have hi : average N i i+shortfall D N i ≤ D := by unfold shortfall; linarith only [lo]
  have a : ∀ j, restore D N i j ^ 2 ≤ average N i j ^ 2 +
      if i = j then 2*D*shortfall D N i else 0 := by
    intro j
    by_cases e : i = j
    · subst j
      rw [restore,if_pos rfl,if_pos rfl]
      linarith only [mul_le_mul_of_nonneg_right hi sf,sq_nonneg (shortfall D N i)]
    · simp [restore,e]
  simpa only [sum_add_distrib,sum_ite_eq,mem_univ,if_true] using
    (sum_le_sum (s := univ) fun j _ => a j)

theorem restore_trace (rows : ∀ i, ∑ j, M i j = D) (le : ∀ i j, N i j ≤ M i j) :
    diagonal M ≤ diagonal (restore D N) ∧
      diagonal (restore D N) ≤ diagonal M + missing M N := by
  have e : diagonal (restore D N) = diagonal N + missing M N := by
    rw [← shortfall_sum rows]
    simp only [diagonal,restore,sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by unfold average; ring
  rw [e]
  have a : diagonal M - diagonal N ≤ missing M N := by
    unfold diagonal missing
    rw [← sum_sub_distrib]
    exact sum_le_sum fun i _ => single_le_sum (f := fun j => M i j-N i j)
      (fun j _ => sub_nonneg.mpr (le i j)) (mem_univ i)
  exact ⟨by linarith only [a],add_le_add_left (sum_le_sum fun i _ => le i i) _⟩

theorem trace_missing (he : Even (Fintype.card A)) (hm : 2 < Fintype.card A)
    (no : ¬ ∃ P : G.Subgraph, P.IsPerfectMatching) (supp : Supported G N)
    (rows : ∀ i, ∑ j, M i j = D) (cols : ∀ j, ∑ i, M i j = D)
    (nn : ∀ i j, 0 ≤ N i j) (le : ∀ i j, N i j ≤ M i j) :
    2*D^2*((Fintype.card A:ℝ)-2)+(diagonal M-2*D)^2 ≤
      energy M*((Fintype.card A:ℝ)-2)+2*Fintype.card A*D*missing M N := by
  have a := trace_barrier he hm no (restore_support supp D) (restore_rows D N)
    (fun j => (sum_congr rfl fun i _ => restore_symm D N i j).trans (restore_rows D N j))
  have p : 0 ≤ D := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card A by omega)
    exact (sum_nonneg fun j _ => (nn i j).trans (le i j)).trans_eq (rows i)
  have e := restore_energy rows cols nn le
  obtain ⟨lo,hi⟩ := restore_trace rows le
  have pn : 0 ≤ diagonal M := sum_nonneg fun i _ => (nn i i).trans (le i i)
  have ps : 0 ≤ (Fintype.card A:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast hm.le)
  linarith only [a,mul_le_mul_of_nonneg_right e ps,mul_le_mul_of_nonneg_left hi p,
    pow_le_pow_left₀ pn lo 2]

#print axioms trace_missing
end Bounds811
