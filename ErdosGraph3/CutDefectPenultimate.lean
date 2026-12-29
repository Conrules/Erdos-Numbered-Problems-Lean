import ErdosGraph3.CutDefectRange

/-!
# Exact reductions of the penultimate fixed-pattern value

With an odd number 2a+1 of vertices the unique minimizer
is K(a,a+1) with one edge removed. With an even number 2a
the candidates are K(a,a) with one edge removed and the
complete K(a−1,a+1). The results apply from sufficientOrder k.
-/

noncomputable section
namespace Bounds766.Cut
open Finset SimpleGraph
open scoped ENat
open scoped Classical

variable {k l n a b : ℕ} {H K : SimpleGraph (Fin k)} {A B : Finset (Fin k)}

variable {r m : ℕ}

lemma witness (u : a ≤ k) (v : l ≤ a*(k-a)) :
    ∃ J : SimpleGraph (Fin k), J.edgeSet.ncard = l ∧ Shape J a := by
  obtain ⟨A,_,s⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (n := a)
    (by simpa using u)
  have b : l ≤ (across A).edgeSet.ncard := by
    rwa [across_size,card_compl,Fintype.card_fin,s]
  obtain ⟨J,e,t⟩ := choose_edges b
  exact ⟨J,t,A,s,e⟩

lemma capacity_even (size : k = 2*a) (ha : 0 < a) :
    (a-1)*(k-(a-1))+1 = a*a := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Nat.succ_sub_one,show k-u = u+2 by omega,Nat.succ_eq_add_one]
  ring

lemma optimal_witness (size : k = 2*a+r) (parity : r ≤ 1) (hk : 2 ≤ k)
    (hn : sufficientOrder k ≤ n) (e : l+1 = a*(a+r)) :
    ∃ J : SimpleGraph (Fin k), J.edgeSet.ncard = l ∧ (∃ A, J ≤ across A) ∧
      (extremalNumber n J : ℕ∞) = minExtremalNumber n k l := by
  have q := top_size size parity
  have h : l ≤ k^2/4 := by omega
  obtain ⟨J,c,t⟩ := minimum n (h.trans (quarter k))
  exact ⟨J,c,optimal_cut hk hn h t.le,t⟩

theorem odd_value (size : k = 2*a+1) (ha : 0 < a) (hn : sufficientOrder k ≤ n)
    (s : Shape H a) (c : H.edgeSet.ncard = l) (e : l+1 = a*(a+1)) :
    minExtremalNumber n k l = (extremalNumber n H : ℕ∞) := by
  obtain ⟨J,t,u,p⟩ := optimal_witness size le_rfl (by omega) hn e
  obtain ⟨f⟩ := (odd_cut size (by rw [t,e]) u).rigid s (t.trans c.symm)
    (by rw [show k-a = a+1 by omega,c,e])
  rw [← p,extremalNumber_congr_right f]

theorem odd_unique (size : k = 2*a+1) (ha : 0 < a) (hn : sufficientOrder k ≤ n)
    (s : Shape H a) (c : H.edgeSet.ncard = l) (e : l+1 = a*(a+1))
    (t : K.edgeSet.ncard = l) :
    (extremalNumber n K : ℕ∞) = minExtremalNumber n k l ↔ Nonempty (K ≃g H) := by
  constructor
  · intro opt
    have q := top_size size le_rfl
    have u := optimal_cut (by omega : 2 ≤ k) hn (by omega) opt.le
    exact (odd_cut size (by rw [t,e]) u).rigid s (t.trans c.symm)
      (by rw [show k-a = a+1 by omega,c,e])
  rintro ⟨f⟩
  rw [extremalNumber_congr_right f,odd_value size ha hn s c e]

theorem even_value (size : k = 2*a) (ha : 0 < a) (hn : sufficientOrder k ≤ n)
    (s : Shape H a) (c : H.edgeSet.ncard = l) (v : Shape K (a-1))
    (b : K.edgeSet.ncard = l) (e : l+1 = a*a) :
    minExtremalNumber n k l =
      (min (extremalNumber n H) (extremalNumber n K) : ℕ) := by
  obtain ⟨J,t,u,p⟩ := optimal_witness (r := 0) size (by decide) (by omega) hn e
  apply le_antisymm
  · rcases le_total (extremalNumber n H) (extremalNumber n K) with h|h
    · rw [min_eq_left h]; exact by_pattern n c
    rw [min_eq_right h]; exact by_pattern n b
  rw [← p]
  apply ENat.natCast_le_natCast.mpr
  rcases even_cut size (by rw [t,e]) u with x|x
  · obtain ⟨f⟩ := x.rigid s (t.trans c.symm)
      (by rw [show k-a = a by omega,c,e])
    rw [extremalNumber_congr_right f]
    exact min_le_left _ _
  obtain ⟨f⟩ := x.rigid v (t.trans b.symm)
    (by have := capacity_even size ha; omega)
  rw [extremalNumber_congr_right f]
  exact min_le_right _ _

#print axioms witness
#print axioms odd_value
#print axioms odd_unique
#print axioms even_value
end Bounds766.Cut
