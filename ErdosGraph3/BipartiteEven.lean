import ErdosGraph3.BipartiteUpper

/-!
# Even colour counts and odd t

The parity obstruction at a full-degree vertex does not need
the spectral estimate. When k is even and t is odd it extends
the bound t k^2 + k to arbitrary t, including t larger than k.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t : ℕ} {S T : Finset V} {x y z : V}

theorem Dense.parity_obstruction (h : Dense G m t) (even : Even (m+1))
    (odd : Odd t) : False := by
  obtain ⟨H,b,w⟩ := h.frame
  obtain ⟨a,r⟩ := w.even
  have f : Odd (top m t) := by
    rw [show top m t = t*(m+1)+1 by unfold top; ring]
    exact (even.mul_left t).add_one
  obtain ⟨i,s⟩ := f.mul odd
  omega

theorem uniform (large : 2 ≤ m) (pos : 0 < t)
    (obstruction : ∀ (G : SimpleGraph (Fin (size m t))) [DecidableRel G.Adj],
       Dense G m t → False) :
    Forces (m+1) 2 (t+1) (size m t) := by
  intro C
  by_contra no
  have l (i : Fin (m+1)) (_ : i ∈ univ) :
      (∑ x, (C.labelGraph i).degree x) + top m t < size m t * top m t := by
    by_contra! g
    apply obstruction (C.labelGraph i)
    exact ⟨large,pos,by nlinarith,Fintype.card_fin _,g,
      fun _ _ ne => Nat.le_of_not_lt fun v => no ⟨i,biclique (C.labelGraph i) ne v⟩⟩
  have a := sum_lt_sum_of_nonempty univ_nonempty l
  rw [sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul] at a
  have e := labels_total C
  unfold size at *
  linarith only [a,e]

end Bounds558.Extremal

namespace Bounds558
open Extremal
variable {k t : ℕ}

theorem upper_even_odd (hk : 3 ≤ k) (e : Even k) (o : Odd t) :
    Forces k 2 (t+1) (t*k^2+k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [show t*(m+1)^2+(m+1) = size m t by unfold size top; ring]
  have p : 0 < t := by obtain ⟨i,hi⟩ := o; omega
  exact uniform (by omega) p fun _ _ h => h.parity_obstruction e o

#print axioms upper_even_odd
end Bounds558
