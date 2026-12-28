import ErdosGraph3.SizeMoment

/-!
# Two levels of degree control

After pruning at most half of the vertices, take a vertex of maximum
red degree D. Its remaining neighbourhood contains a set of order at
least D/2 with maximum red degree L satisfying D L² ≤ 12 N.
-/

noncomputable section
namespace Bounds567
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {N D : ℕ}

lemma prune (S : Finset V) (f : V → ℕ) (M : ℕ)
    (cost : 2 * ∑ x ∈ S, f x ≤ #S * M) :
    #S ≤ 2 * #(S.filter (fun x => f x ≤ M)) := by
  let T := S.filter (fun x => ¬ f x ≤ M)
  have exp : #T * (M+1) ≤ ∑ x ∈ S, f x := by
    calc
      _ = ∑ _x ∈ T, (M+1) := by simp
      _ ≤ ∑ x ∈ T, f x :=
        sum_le_sum (fun _ hx => Nat.lt_of_not_ge (mem_filter.mp hx).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
  have partition : #(S.filter (fun x => f x ≤ M)) + #T = #S :=
    card_filter_add_card_filter_not _
  by_contra! bad
  have q : #S < 2 * #T := by omega
  have e := Nat.mul_le_mul_right M q.le
  nlinarith

lemma local_sq {t : ℕ} (a : D ≤ N) (b : D * (t * (t-1)) ≤ 8*N) :
    D * t^2 ≤ 12*N := by
  have p : 3 * t^2 ≤ 4 * (t * (t-1)) + 4 := by
    rcases t with _ | t
    · decide
    rw [Nat.succ_sub_one]
    nlinarith [sq_nonneg ((t:ℤ) - 1)]
  have u := Nat.mul_le_mul_left D p
  nlinarith

variable [Fintype V] {G : SimpleGraph V}

lemma first_prune (eq : Fintype.card V = N) (pos : 0 < N) (no : ¬ H5 ⊑ G) :
    ∃ S : Finset V, N ≤ 2 * #S ∧ ∃ x ∈ S, load G x ≤ 4 * N ∧
      ∀ y ∈ S, deg G S y ≤ deg G S x := by
  let S := univ.filter (fun x => load G x ≤ 4 * N)
  have sz : N ≤ 2 * #S := by
    have q := total_load no
    rw [eq] at q
    have h := prune univ (load G) (4*N) (by rw [card_univ,eq]; nlinarith)
    rwa [card_univ,eq] at h
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx,hi⟩ := exists_max_image S (deg G S) ne
  exact ⟨S,sz,x,hx,(mem_filter.mp hx).2,hi⟩

lemma second_prune (eq : Fintype.card V = N) {x : V} (low : load G x ≤ 4 * N)
    (U : Finset V) (hu : ∀ y ∈ U, G.Adj x y) (size : #U = D) (pos : 0 < D) :
    ∃ B ⊆ U, D ≤ 2 * #B ∧ ∃ L : ℕ, D * L^2 ≤ 12*N ∧ ∀ y ∈ B, deg G B y ≤ L := by
  let f (y : V) := D * (deg G U y * (deg G U y - 1))
  let B := U.filter (fun y => f y ≤ 8*N)
  have sz : D ≤ 2 * #B := by
    have p := Nat.mul_le_mul_left D ((local_load hu).trans low)
    have h := prune U f (8*N) (by
      unfold f
      rw [← Finset.mul_sum, size]
      nlinarith)
    rwa [size] at h
  obtain ⟨y,hy,hmax⟩ := exists_max_image B (deg G U) (card_pos.mp (by omega))
  have sub : B ⊆ U := filter_subset _ _
  have small : D ≤ N := by rw [← size, ← eq]; exact card_le_univ _
  exact ⟨B,sub,sz,deg G U y,local_sq small (mem_filter.mp hy).2,
    fun z hz => (deg_mono G sub z).trans (hmax z hz)⟩

#print axioms first_prune
#print axioms second_prune
end Bounds567
