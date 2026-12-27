import ErdosGraph3.TwelveHall
import ErdosGraph3.TwelveCount
import ErdosGraph3.TwelveExact

/-!
# A vertex is concentrated on a row or has a rich completion

Use one threshold on the product of the three cell sizes.
A heavy permutation either closes a rainbow rectangle itself, or
agrees with an original row. In the latter case a heavy mistake
away from the diagonal suffices. This first estimate forces every
ordinary off-diagonal cell to have mass at least r. A second use
of a marked completion detects much smaller mistakes of size p,
provided pr ≥ q². At most one free column has the diagonal type.
-/

namespace Bounds811.Twelve
open Finset

def Rich (X : Mass) (q : ℕ) : Prop :=
  ∃ g u v : J → I, Full g u v ∧
    q^3 ≤ X (v 0) (g 0) * X (v 1) (g 1) * X (v 2) (g 2)

variable {X : Mass} {d b p q r : ℕ} {a : I}

theorem rich_of {g u v : J → I} (h : Full g u v)
    (hg : ∀ j, q ≤ X (v j) (g j)) : Rich X q := by
  refine ⟨g,u,v,h,?_⟩
  rw [pow_succ,sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul (hg 0) (hg 1)) (hg 2)

private theorem bound_row (h : Margins X d b)
    (he : ∀ j c, a ≠ j → c ≠ L a j → X j c ≤ p)
    (j : I) (ne : a ≠ j) : d ≤ X j (L a j) + (b+12*p) := by
  have hl := omit_small (X j) {L a j} (q := p)
    fun c hn => he j c ne (by simpa using hn)
  rw [sum_singleton] at hl
  have := h.low j
  omega

private theorem improve (h : Margins X d b) (no : ¬ Rich X q)
    (hπ : ∀ j, q ≤ X j (L a j)) (hr : r+b+12*q ≤ d) (hp : q^2 ≤ p*r) :
    ∀ j c, a ≠ j → c ≠ L a j → X j c ≤ p := by
  have base (j c : I) (ne : a ≠ j) (hc : c ≠ L a j) : X j c ≤ q := by
    by_contra! gt
    obtain ⟨S,hs,hs'⟩ := corner_count ne hc
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < #S by omega)
    apply no
    apply rich_of (hs' t ht)
    intro l
    induction l using Fin.cases with
    | zero => exact gt.le
    | succ l => simpa only [first,join_succ] using hπ (t.2 l)
  have heavy (j : I) (ne : a ≠ j) : r ≤ X j (L a j) := by
    have := bound_row h base j ne
    omega
  intro j c ne hc
  by_contra! gt
  obtain ⟨S,hs,hs'⟩ := corner_count ne hc
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < #S by omega)
  have full := hs' t ht
  have hu : t.2 0 ≠ t.2 1 := by
    have hi := Full.cols full
    have hne := hi.ne (by decide : (0 : Fin 2).succ ≠ (1 : Fin 2).succ)
    simpa only [join_succ] using hne
  refine no ⟨first a c t,t.1,join j t.2,full,?_⟩
  change q^3 ≤ X j c * X (t.2 0) (L a (t.2 0)) * X (t.2 1) (L a (t.2 1))
  rw [pow_succ]
  by_cases hne : a ≠ t.2 0
  · exact Nat.mul_le_mul (hp.trans (Nat.mul_le_mul gt.le (heavy _ hne))) (hπ _)
  have hne' : a ≠ t.2 1 := fun eq => hu ((not_not.mp hne).symm.trans eq)
  rw [mul_right_comm (X j c)]
  exact Nat.mul_le_mul (hp.trans (Nat.mul_le_mul gt.le (heavy _ hne'))) (hπ _)

theorem Margins.near (h : Margins X d b) (hd : 12*b+42*(q-1) < d)
    (no : ¬ Rich X q) (hr : r+b+12*q ≤ d) (hp : q^2 ≤ p*r) :
    ∃ a : I, ∀ j, d ≤ X j (L a j) + (13*b+144*p) := by
  obtain ⟨π,hi,hπ⟩ := h.heavy hd
  have bad : ¬ Found π := by
    rintro ⟨u,v,e⟩
    exact no (rich_of e fun j => hπ _)
  obtain ⟨a,rfl⟩ := compatible hi bad
  have flat := bound_row h (improve h no hπ hr hp)
  have off (c : I) (hc : c ≠ L a a) : X a c ≤ b+12*p := by
    obtain ⟨j,rfl⟩ := onto a c
    have ne : a ≠ j := fun e => hc (by rw [e])
    have hl : ∑ i ∈ ({a,j} : Finset I), X i (L a j) ≤ d :=
      (sum_le_sum_of_subset (subset_univ _)).trans (h.high _)
    rw [sum_pair ne] at hl
    have := flat j ne
    omega
  refine ⟨a,fun j => ?_⟩
  rcases eq_or_ne a j with rfl|ne
  · have hl := omit_small (X a) {L a a} (q := b+12*p)
      fun c hn => off c (by simpa using hn)
    rw [sum_singleton] at hl
    have := h.low a
    omega
  have := flat j ne
  omega

#print axioms Margins.near
end Bounds811.Twelve
