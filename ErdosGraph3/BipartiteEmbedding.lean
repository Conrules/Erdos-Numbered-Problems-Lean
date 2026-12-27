import ErdosGraph3.BipartiteMixing
import Mathlib.Data.Nat.Sqrt

/-!
# An effective embedding lemma for symmetric sign patterns

At a step with n labels left, thin their candidate sets to
reserve(q,n) elements each. By the second moment there is a
choice with bias at most √((n−1)q) on every remaining set. Restrict
each remaining candidate set to the prescribed sign. Even
allowing one zero argument, enough candidates remain.

The proof does not require estimates for character sums of
degree higher than two. Injectivity of the final labels follows
from the orthogonality of the prescribed sign pattern.
-/

noncomputable section
namespace Bounds558.Signs
open Finset
open scoped Classical

variable {I K : Type} [Fintype I] [Field K] [Fintype K] [DecidableEq K]
  {S : I → I → ℤ} {a : I → K}

local notation "χ" => quadraticChar K

omit [Fintype I] in
theorem choose_label (odd : ringChar K ≠ 2) (J : Finset I)
    (A : I → Finset K) (C : Finset K) (pos : 0 < #C)
    (size : ∀ j ∈ J, #(A j) = #C) :
    ∃ x ∈ C, ∀ j ∈ J, bias (A j) x ^ 2 ≤ (Nat.sqrt (#J * Fintype.card K):ℤ)^2 := by
  have upper (j : I) (hj : j ∈ J) :
      (∑ x ∈ C, bias (A j) x ^ 2) ≤ (#C:ℤ) * Fintype.card K := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun x _ _ =>
      sq_nonneg (bias (A j) x))).trans
    rw [← size j hj]
    exact energy odd _
  by_contra! no
  have lower (x : K) (hx : x ∈ C) :
      (#J:ℤ)*Fintype.card K < ∑ j ∈ J, bias (A j) x ^ 2 := by
    obtain ⟨j,hj,h⟩ := no x hx
    have v : (#J:ℤ)*Fintype.card K < bias (A j) x ^ 2 := by
      by_contra! e
      have f : (bias (A j) x).natAbs^2 ≤ #J*Fintype.card K := by
        have u : (((bias (A j) x).natAbs:ℤ))^2 ≤ (#J:ℤ)*Fintype.card K := by
          rw [Int.natCast_natAbs,sq_abs]; exact e
        exact_mod_cast u
      have t := Nat.pow_le_pow_left (Nat.le_sqrt'.mpr f) 2
      have k := (show ((bias (A j) x).natAbs:ℤ)^2 ≤
          (Nat.sqrt (#J * Fintype.card K):ℤ)^2 by exact_mod_cast t)
      rw [Int.natCast_natAbs,sq_abs] at k
      exact h.not_ge k
    exact v.trans_le (single_le_sum (f := fun j => bias (A j) x ^ 2)
      (fun _ _ => sq_nonneg _) hj)
  have a := sum_lt_sum_of_nonempty (card_pos.mp pos) lower
  rw [sum_comm (s := C) (t := J)] at a
  have z := a.trans_le (sum_le_sum upper)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at z
  linarith only [z]

def reserve (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*reserve q n + Nat.sqrt (n*q) + 1

theorem reserve_succ (q n : ℕ) :
    reserve q (n+1) = 2*reserve q n + Nat.sqrt (n*q) + 1 := rfl

theorem Pattern.embed_on (p : Pattern S) (odd : ringChar K ≠ 2)
    (J : Finset I) (A : I → Finset K)
    (size : ∀ i ∈ J, reserve (Fintype.card K) #J ≤ #(A i)) :
    ∃ a : I → K, (∀ i ∈ J, a i ∈ A i) ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → χ (a i+a j) = S i j := by
  induction J using Finset.induction_on generalizing A with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert i J hi ih =>
    have f (j : I) : ∃ D : Finset K, D ⊆ A j ∧
        (j ∈ insert i J → #D = reserve (Fintype.card K) (#J+1)) := by
      by_cases h : j ∈ insert i J
      · have u := size j h
        rw [card_insert_of_notMem hi] at u
        obtain ⟨D,a,b⟩ := exists_subset_card_eq u
        exact ⟨D,a,fun _ => b⟩
      exact ⟨∅,empty_subset _,fun a => (h a).elim⟩
    choose D hD hN using f
    have n := hN i (mem_insert_self i J)
    obtain ⟨x,hx,z⟩ := choose_label odd J D (D i)
      (by rw [n,reserve_succ]; omega)
      (fun j hj => (hN j (mem_insert_of_mem hj)).trans n.symm)
    let W (j : I) := bin (S i j) x (D j)
    have small (j : I) (hj : j ∈ J) : reserve (Fintype.card K) #J ≤ #(W j) := by
      apply retain (p.sign i j) _ (z j hj)
      rw [hN j (mem_insert_of_mem hj),reserve_succ]
    obtain ⟨b,hb,eq⟩ := ih W small
    let a (j : I) := if i = j then x else b j
    have ai : a i = x := if_pos rfl
    have aj (j : I) (hj : j ∈ J) : a j = b j :=
      if_neg (show i ≠ j from fun u => hi (u.symm ▸ hj))
    have match_i (j : I) (hj : j ∈ J) : χ (a i+a j) = S i j := by
      rw [ai,aj j hj]
      exact (mem_filter.mp (hb j hj)).2
    refine ⟨a,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · rw [ai]
        exact hD _ hx
      rw [aj _ h]
      exact hD _ (mem_filter.mp (hb _ h)).1
    intro j hj k hk ne
    rcases mem_insert.mp hj with h|h
    · subst j
      exact match_i k (mem_of_mem_insert_of_ne hk ne.symm)
    rcases mem_insert.mp hk with h'|h'
    · subst k
      rw [add_comm,p.symm]
      exact match_i j h
    rw [aj _ h,aj _ h']
    exact eq _ h _ h' ne

theorem Pattern.realize (p : Pattern S) (odd : ringChar K ≠ 2)
    (enough : 2*reserve (Fintype.card K) (Fintype.card I)+1 ≤ Fintype.card K) :
    ∃ a : I → K, ∀ i j, χ (a i+a j) = S i j := by
  let A (i : I) := initial K (S i i)
  have sz (i : I) (_ : i ∈ univ) : reserve (Fintype.card K) #(@univ I _) ≤ #(A i) := by
    rw [card_univ]
    unfold A
    have h := start_size odd (p.sign i i)
    omega
  obtain ⟨a,ha,e⟩ := p.embed_on odd univ A sz
  refine ⟨a,fun i j => ?_⟩
  by_cases h : i = j
  · subst j; exact (mem_filter.mp (ha i (mem_univ i))).2
  exact e _ (mem_univ _) _ (mem_univ _) h

#print axioms choose_label
#print axioms Pattern.realize
end Bounds558.Signs
